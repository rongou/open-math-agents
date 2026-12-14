import OMAStatements.S_mo_23114

open OMA.S_mo_23114

namespace OMA.P_mo_23114

-- ============================================================================
-- Section 1: Finite Group & Linear Algebra Foundations
-- ============================================================================

private theorem grp_inv_one {G : Type} {n : Nat} (grp : FinGrp G n) :
    grp.inv grp.one = grp.one := by
  have h := grp.mul_one (grp.inv grp.one)
  rw [grp.mul_left_inv] at h
  exact h.symm

private theorem grp_mul_left_cancel {G : Type} {n : Nat} (grp : FinGrp G n)
    {a b c : G} (h : grp.mul a b = grp.mul a c) : b = c := by
  have h1 := congrArg (grp.mul (grp.inv a)) h
  rw [← grp.mul_assoc, ← grp.mul_assoc, grp.mul_left_inv, grp.one_mul, grp.one_mul] at h1
  exact h1

private theorem grp_mul_right_cancel {G : Type} {n : Nat} (grp : FinGrp G n)
    {a b c : G} (h : grp.mul a c = grp.mul b c) : a = b := by
  have h1 := congrArg (fun x => grp.mul x (grp.inv c)) h
  rw [grp.mul_assoc, grp.mul_assoc, grp.mul_right_inv, grp.mul_one, grp.mul_one] at h1
  exact h1

private theorem grp_inv_inv {G : Type} {n : Nat} (grp : FinGrp G n) (a : G) :
    grp.inv (grp.inv a) = a := by
  apply grp_mul_left_cancel grp (a := grp.inv a)
  rw [grp.mul_right_inv, grp.mul_left_inv]

private theorem grp_inv_mul {G : Type} {n : Nat} (grp : FinGrp G n) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  apply grp_mul_left_cancel grp (a := grp.mul a b)
  rw [grp.mul_right_inv, grp.mul_assoc, ← grp.mul_assoc b, grp.mul_right_inv,
    grp.one_mul, grp.mul_right_inv]

private theorem grpHom_inv {G H : Type} {n m : Nat} {grpG : FinGrp G n} {grpH : FinGrp H m}
    (f : GrpHom grpG grpH) (a : G) : f.toFun (grpG.inv a) = grpH.inv (f.toFun a) := by
  apply grp_mul_left_cancel grpH (a := f.toFun a)
  rw [← f.map_mul, grpG.mul_right_inv, f.map_one, grpH.mul_right_inv]

private def grpPow {G : Type} {n : Nat} (grp : FinGrp G n) (g : G) : Nat → G
  | 0 => grp.one
  | k + 1 => grp.mul g (grpPow grp g k)

private theorem grpPow_add {G : Type} {n : Nat} (grp : FinGrp G n) (g : G) (a b : Nat) :
    grpPow grp g (a + b) = grp.mul (grpPow grp g a) (grpPow grp g b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (grp.one_mul _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [grpPow]
    rw [ih, grp.mul_assoc]

private theorem grpHom_pow {G H : Type} {n m : Nat} {grpG : FinGrp G n} {grpH : FinGrp H m}
    (f : GrpHom grpG grpH) (g : G) (k : Nat) :
    f.toFun (grpPow grpG g k) = grpPow grpH (f.toFun g) k := by
  induction k with
  | zero => exact f.map_one
  | succ k ih => dsimp only [grpPow]; rw [f.map_mul, ih]

private def grpHomComp {G H L : Type} {n m k : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m} {grpL : FinGrp L k}
    (g : GrpHom grpH grpL) (f : GrpHom grpG grpH) : GrpHom grpG grpL where
  toFun x := g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul a b := by rw [f.map_mul, g.map_mul]

private theorem grpHomComp_embed {G H L : Type} {n m k : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m} {grpL : FinGrp L k}
    {g : GrpHom grpH grpL} {f : GrpHom grpG grpH}
    (hg : IsGrpEmbed g) (hf : IsGrpEmbed f) : IsGrpEmbed (grpHomComp g f) :=
  fun _ _ h => hf (hg h)

-- ----------------------------------------------------------------------------
-- Section 1b: Finite Sums & Matrix / Vector Algebra over a Field K
-- ----------------------------------------------------------------------------

private theorem foldl_add_shift {K : Type} [Field K] {α : Type} (l : List α)
    (f : α → K) (a : K) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + f x), ih (f x), add_assoc]

private theorem finSum_zero {K : Type} [Field K] {d : Nat} :
    finSum (K := K) (d := d) (fun _ => 0) = 0 := by
  unfold finSum
  have h : ∀ (l : List (Fin d)) (a : K), l.foldl (fun acc _ => acc + 0) a = a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons _ xs ih => intro a; dsimp only [List.foldl]; rw [add_zero]; exact ih a
  exact h _ 0

private theorem finSum_congr {K : Type} [Field K] {d : Nat} {f g : Fin d → K}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSum_add {K : Type} [Field K] {d : Nat} (f g : Fin d → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  have h : ∀ (l : List (Fin d)),
      l.foldl (fun acc i => acc + (f i + g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_shift xs (fun i => f i + g i), foldl_add_shift xs f, foldl_add_shift xs g, ih]
      calc f x + g x + (xs.foldl (fun acc i => acc + f i) 0 + xs.foldl (fun acc i => acc + g i) 0)
          = f x + (g x + (xs.foldl (fun acc i => acc + f i) 0 + xs.foldl (fun acc i => acc + g i) 0)) :=
              add_assoc _ _ _
        _ = f x + (xs.foldl (fun acc i => acc + f i) 0 + (g x + xs.foldl (fun acc i => acc + g i) 0)) := by
              rw [add_left_comm (g x)]
        _ = (f x + xs.foldl (fun acc i => acc + f i) 0) + (g x + xs.foldl (fun acc i => acc + g i) 0) :=
              (add_assoc _ _ _).symm
  exact h _

private theorem finSum_mul_left {K : Type} [Field K] {d : Nat} (c : K) (f : Fin d → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  have h : ∀ (l : List (Fin d)),
      l.foldl (fun acc i => acc + c * f i) 0 = c * l.foldl (fun acc i => acc + f i) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_shift xs (fun i => c * f i), foldl_add_shift xs f, ih, mul_add]
  exact h _

private theorem finSum_mul_right {K : Type} [Field K] {d : Nat} (f : Fin d → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  calc finSum (fun i => f i * c)
      = finSum (fun i => c * f i) := finSum_congr (fun i => mul_comm _ _)
    _ = c * finSum f := finSum_mul_left c f
    _ = finSum f * c := mul_comm _ _

private theorem finSum_single {K : Type} [Field K] {d : Nat} (i₀ : Fin d) (f : Fin d → K)
    (h : ∀ i, i ≠ i₀ → f i = 0) : finSum f = f i₀ := by
  unfold finSum
  have hmem : i₀ ∈ List.finRange d := List.mem_finRange i₀
  have hnd : (List.finRange d).Nodup := List.nodup_finRange d
  have hgen : ∀ (l : List (Fin d)), l.Nodup →
      (i₀ ∈ l → l.foldl (fun acc i => acc + f i) 0 = f i₀) ∧
      (i₀ ∉ l → l.foldl (fun acc i => acc + f i) 0 = 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨fun hm => False.elim (List.not_mem_nil hm), fun _ => rfl⟩
    | cons x xs ih =>
      intro hnd_c
      rcases List.nodup_cons.mp hnd_c with ⟨hx_not, hnd_xs⟩
      rcases ih hnd_xs with ⟨ih_in, ih_out⟩
      constructor
      · intro hm
        simp only [List.foldl_cons, zero_add]
        rw [foldl_add_shift xs f]
        rcases List.mem_cons.mp hm with rfl | hm_xs
        · rw [ih_out hx_not, add_zero]
        · have hne : x ≠ i₀ := fun heq => hx_not (heq ▸ hm_xs)
          rw [h x hne, zero_add, ih_in hm_xs]
      · intro hnm
        simp only [List.foldl_cons, zero_add]
        rw [foldl_add_shift xs f]
        have hne : x ≠ i₀ := fun heq => hnm (heq ▸ List.mem_cons_self)
        have hnm_xs : i₀ ∉ xs := fun hm => hnm (List.mem_cons_of_mem x hm)
        rw [h x hne, zero_add, ih_out hnm_xs]
  exact (hgen _ hnd).1 hmem

private theorem finSum_swap {K : Type} [Field K] {d₁ d₂ : Nat} (f : Fin d₁ → Fin d₂ → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  have h : ∀ (l : List (Fin d₁)),
      l.foldl (fun acc i => acc + finSum (fun j => f i j)) 0 =
      finSum (fun j => l.foldl (fun acc i => acc + f i j) 0) := by
    intro l
    induction l with
    | nil => exact finSum_zero.symm
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_shift xs (fun i => finSum (fun j => f i j)), ih]
      have hfun : (fun j => xs.foldl (fun acc i => acc + f i j) (f x j)) =
          (fun j => f x j + xs.foldl (fun acc i => acc + f i j) 0) := by
        funext j; exact foldl_add_shift xs (fun i => f i j) (f x j)
      rw [hfun, finSum_add]
  exact h (List.finRange d₁)

private theorem finSum_bij {K : Type} [Field K] {d₁ d₂ : Nat}
    (e : Fin d₁ → Fin d₂) (eInv : Fin d₂ → Fin d₁)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j)
    (f : Fin d₂ → K) :
    finSum (fun i => f (e i)) = finSum f := by
  have h1 : finSum (fun i => f (e i)) =
      finSum (fun i => finSum (fun j => if j = e i then f j else 0)) := by
    apply finSum_congr
    intro i
    rw [finSum_single (e i) (fun j => if j = e i then f j else 0) (fun j hj => if_neg hj)]
    simp
  rw [h1, finSum_swap]
  apply finSum_congr
  intro j
  rw [finSum_single (eInv j) (fun i => if j = e i then f j else 0)]
  · rw [if_pos (hr j).symm]
  · intro i hi
    apply if_neg
    intro heq
    apply hi
    have h2 := congrArg eInv heq
    rw [hl i] at h2
    exact h2.symm

private theorem finSum_succ {K : Type} [Field K] {d : Nat} (f : Fin (d + 1) → K) :
    finSum f = f ⟨0, Nat.zero_lt_succ d⟩ + finSum (fun i : Fin d => f i.succ) := by
  unfold finSum
  rw [List.finRange_succ]
  simp only [List.foldl_cons, zero_add]
  rw [foldl_add_shift]
  congr 1
  have hmap : ∀ (l : List (Fin d)) (a : K),
      (l.map Fin.succ).foldl (fun acc i => acc + f i) a =
      l.foldl (fun acc i => acc + f i.succ) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons]; exact ih _
  exact hmap (List.finRange d) 0

private theorem vecAdd_comm {K : Type} [Field K] {d : Nat} (u v : Vec K d) :
    vecAdd u v = vecAdd v u := funext fun i => add_comm (u i) (v i)

private theorem vecAdd_assoc {K : Type} [Field K] {d : Nat} (u v w : Vec K d) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := funext fun i => add_assoc (u i) (v i) (w i)

private theorem vecAdd_zero {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    vecAdd v vecZero = v := funext fun i => add_zero (v i)

private theorem vecZero_add {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    vecAdd vecZero v = v := funext fun i => zero_add (v i)

private def vecNeg {K : Type} [Field K] {d : Nat} (v : Vec K d) : Vec K d := fun i => -(v i)
private def vecSub {K : Type} [Field K] {d : Nat} (u v : Vec K d) : Vec K d := fun i => u i - v i

private theorem vecScale_zero {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    vecScale (0 : K) v = vecZero := funext fun i => zero_mul (v i)

private theorem vecScale_one {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    vecScale (1 : K) v = v := funext fun i => one_mul (v i)

private theorem vecScale_mul {K : Type} [Field K] {d : Nat} (a b : K) (v : Vec K d) :
    vecScale a (vecScale b v) = vecScale (a * b) v := funext fun i => (mul_assoc a b (v i)).symm

private theorem vecScale_add {K : Type} [Field K] {d : Nat} (a : K) (u v : Vec K d) :
    vecScale a (vecAdd u v) = vecAdd (vecScale a u) (vecScale a v) :=
  funext fun i => mul_add a (u i) (v i)

private theorem vecAdd_scale {K : Type} [Field K] {d : Nat} (a b : K) (v : Vec K d) :
    vecScale (a + b) v = vecAdd (vecScale a v) (vecScale b v) :=
  funext fun i => add_mul a b (v i)

private theorem vecSub_eq_add_neg {K : Type} [Field K] {d : Nat} (u v : Vec K d) :
    vecSub u v = vecAdd u (vecScale (-1 : K) v) := by
  funext i; dsimp only [vecSub, vecAdd, vecScale]; rw [neg_one_mul, sub_eq_add_neg]

private theorem vecSub_self {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    vecSub v v = vecZero := funext fun i => sub_self (v i)

private theorem vecSub_eq_zero_iff {K : Type} [Field K] {d : Nat} (u v : Vec K d) :
    vecSub u v = vecZero ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    exact sub_eq_zero.mp hi
  · intro h; subst h; exact vecSub_self u

private theorem matVec_id {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    matVec (matId d) v = v := by
  funext i
  dsimp only [matVec, matId]
  rw [finSum_single i (fun j => (if i = j then (1 : K) else 0) * v j)]
  · simp
  · intro j hj; rw [if_neg hj.symm, zero_mul]

private theorem matVec_mul {K : Type} [Field K] {d : Nat} (A B : Mat K d) (v : Vec K d) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  dsimp only [matVec, matMul]
  calc finSum (fun j => finSum (fun k => A i k * B k j) * v j)
      = finSum (fun j => finSum (fun k => A i k * B k j * v j)) :=
          finSum_congr (fun j => (finSum_mul_right _ _).symm)
    _ = finSum (fun k => finSum (fun j => A i k * (B k j * v j))) := by
          rw [finSum_swap]
          exact finSum_congr (fun k => finSum_congr (fun j => mul_assoc _ _ _))
    _ = finSum (fun k => A i k * finSum (fun j => B k j * v j)) :=
          finSum_congr (fun k => finSum_mul_left _ _)

private theorem matVec_add {K : Type} [Field K] {d : Nat} (A : Mat K d) (u v : Vec K d) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  dsimp only [matVec, vecAdd]
  rw [← finSum_add]
  exact finSum_congr (fun j => mul_add _ _ _)

private theorem matVec_smul {K : Type} [Field K] {d : Nat} (A : Mat K d) (c : K) (v : Vec K d) :
    matVec A (vecScale c v) = vecScale c (matVec A v) := by
  funext i
  dsimp only [matVec, vecScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => by rw [← mul_assoc, mul_comm (A i j) c, mul_assoc])

private theorem matVec_zero {K : Type} [Field K] {d : Nat} (A : Mat K d) :
    matVec A vecZero = vecZero := by
  funext i
  dsimp only [matVec, vecZero]
  rw [finSum_congr (fun j => mul_zero (A i j)), finSum_zero]

private theorem matMul_id_left {K : Type} [Field K] {d : Nat} (A : Mat K d) :
    matMul (matId d) A = A := by
  funext i j
  dsimp only [matMul, matId]
  rw [finSum_single i (fun k => (if i = k then (1 : K) else 0) * A k j)]
  · simp
  · intro k hk; rw [if_neg hk.symm, zero_mul]

private theorem matMul_id_right {K : Type} [Field K] {d : Nat} (A : Mat K d) :
    matMul A (matId d) = A := by
  funext i j
  dsimp only [matMul, matId]
  rw [finSum_single j (fun k => A i k * (if k = j then (1 : K) else 0))]
  · simp
  · intro k hk; rw [if_neg hk, mul_zero]

private theorem matMul_assoc {K : Type} [Field K] {d : Nat} (A B C : Mat K d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  calc finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => A i l * B l k * C k j)) :=
          finSum_congr (fun k => (finSum_mul_right _ _).symm)
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
          rw [finSum_swap]
          exact finSum_congr (fun l => finSum_congr (fun k => mul_assoc _ _ _))
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) :=
          finSum_congr (fun l => finSum_mul_left _ _)

private def stdBasis {K : Type} [Field K] {d : Nat} (i : Fin d) : Vec K d :=
  fun j => if j = i then 1 else 0

private theorem matVec_stdBasis {K : Type} [Field K] {d : Nat} (A : Mat K d) (j : Fin d) :
    matVec A (stdBasis j) = fun i => A i j := by
  funext i
  dsimp only [matVec, stdBasis]
  rw [finSum_single j (fun k => A i k * (if k = j then 1 else 0))]
  · simp
  · intro k hk; rw [if_neg hk, mul_zero]

private theorem mat_eq_of_matVec_eq {K : Type} [Field K] {d : Nat} {A B : Mat K d}
    (h : ∀ v : Vec K d, matVec A v = matVec B v) : A = B := by
  funext i j
  have hj := congrFun (h (stdBasis j)) i
  rw [matVec_stdBasis, matVec_stdBasis] at hj
  exact hj

private def linComb {K : Type} [Field K] {d k : Nat} (cs : Fin k → K) (vs : Fin k → Vec K d) :
    Vec K d :=
  fun i => finSum (fun j => cs j * vs j i)

private theorem vec_eq_linComb_stdBasis {K : Type} [Field K] {d : Nat} (v : Vec K d) :
    v = linComb v (stdBasis (K := K) (d := d)) := by
  funext i
  dsimp only [linComb, stdBasis]
  rw [finSum_single i (fun j => v j * (if i = j then 1 else 0))]
  · simp
  · intro j hj; rw [if_neg hj.symm, mul_zero]

private theorem matVec_linComb {K : Type} [Field K] {d k : Nat} (A : Mat K d)
    (cs : Fin k → K) (vs : Fin k → Vec K d) :
    matVec A (linComb cs vs) = linComb cs (fun j => matVec A (vs j)) := by
  funext i
  dsimp only [matVec, linComb]
  calc finSum (fun r => A i r * finSum (fun j => cs j * vs j r))
      = finSum (fun r => finSum (fun j => A i r * (cs j * vs j r))) :=
          finSum_congr (fun r => (finSum_mul_left _ _).symm)
    _ = finSum (fun j => finSum (fun r => cs j * (A i r * vs j r))) := by
          rw [finSum_swap]
          exact finSum_congr (fun j => finSum_congr (fun r => by
            rw [← mul_assoc, mul_comm (A i r) (cs j), mul_assoc]))
    _ = finSum (fun j => cs j * finSum (fun r => A i r * vs j r)) :=
          finSum_congr (fun j => finSum_mul_left _ _)

private theorem linComb_add {K : Type} [Field K] {d k : Nat}
    (c₁ c₂ : Fin k → K) (vs : Fin k → Vec K d) :
    vecAdd (linComb c₁ vs) (linComb c₂ vs) = linComb (fun j => c₁ j + c₂ j) vs := by
  funext i
  dsimp only [vecAdd, linComb]
  rw [← finSum_add]
  exact finSum_congr (fun j => (add_mul _ _ _).symm)

private theorem linComb_smul {K : Type} [Field K] {d k : Nat}
    (a : K) (cs : Fin k → K) (vs : Fin k → Vec K d) :
    vecScale a (linComb cs vs) = linComb (fun j => a * cs j) vs := by
  funext i
  dsimp only [vecScale, linComb]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => (mul_assoc _ _ _).symm)

private theorem linComb_zero {K : Type} [Field K] {d k : Nat} (vs : Fin k → Vec K d) :
    linComb (fun _ => (0 : K)) vs = vecZero := by
  funext i
  dsimp only [linComb, vecZero]
  rw [finSum_congr (fun j => zero_mul _), finSum_zero]

private theorem linComb_stdBasis_coeff {K : Type} [Field K] {d k : Nat}
    (vs : Fin k → Vec K d) (j₀ : Fin k) :
    linComb (stdBasis j₀) vs = vs j₀ := by
  funext i
  dsimp only [linComb, stdBasis]
  rw [finSum_single j₀ (fun j => (if j = j₀ then 1 else 0) * vs j i)]
  · simp
  · intro j hj; rw [if_neg hj, zero_mul]

private theorem linComb_comp {K : Type} [Field K] {d k m : Nat}
    (cs : Fin k → K) (M : Fin k → Fin m → K) (ws : Fin m → Vec K d) :
    linComb cs (fun j => linComb (M j) ws) =
    linComb (fun l => finSum (fun j => cs j * M j l)) ws := by
  funext i
  dsimp only [linComb]
  calc finSum (fun j => cs j * finSum (fun l => M j l * ws l i))
      = finSum (fun j => finSum (fun l => cs j * (M j l * ws l i))) :=
          finSum_congr (fun j => (finSum_mul_left _ _).symm)
    _ = finSum (fun l => finSum (fun j => cs j * M j l * ws l i)) := by
          rw [finSum_swap]
          exact finSum_congr (fun l => finSum_congr (fun j => (mul_assoc _ _ _).symm))
    _ = finSum (fun l => finSum (fun j => cs j * M j l) * ws l i) :=
          finSum_congr (fun l => finSum_mul_right _ _)

-- ----------------------------------------------------------------------------
-- Section 1c: Linear Independence, Span, Steinitz Exchange & Basis Existence
-- ----------------------------------------------------------------------------

private def LinIndep {K : Type} [Field K] {d k : Nat} (vs : Fin k → Vec K d) : Prop :=
  ∀ cs : Fin k → K, linComb cs vs = vecZero → ∀ j, cs j = 0

private def inSpan {K : Type} [Field K] {d k : Nat} (vs : Fin k → Vec K d) (v : Vec K d) : Prop :=
  ∃ cs : Fin k → K, linComb cs vs = v

private def spanSubspace {K : Type} [Field K] {d k : Nat} (vs : Fin k → Vec K d) :
    VecSubspace K d where
  mem := inSpan vs
  zero_mem := ⟨fun _ => 0, linComb_zero vs⟩
  add_mem := fun _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨fun j => c₁ j + c₂ j, by rw [← linComb_add, h₁, h₂]⟩
  smul_mem := fun a _ ⟨c, hc⟩ => ⟨fun j => a * c j, by rw [← linComb_smul, hc]⟩

private theorem linIndep_stdBasis {K : Type} [Field K] {d : Nat} :
    LinIndep (stdBasis (K := K) (d := d)) := by
  intro cs h j
  have hj := congrFun h j
  dsimp only [linComb, stdBasis, vecZero] at hj
  rw [finSum_single j (fun i => cs i * (if j = i then 1 else 0))] at hj
  · simpa using hj
  · intro i hi; rw [if_neg hi.symm, mul_zero]

private theorem subspace_mem_linComb {K : Type} [Field K] {d k : Nat}
    (W : VecSubspace K d) (cs : Fin k → K) (vs : Fin k → Vec K d)
    (hvs : ∀ j, W.mem (vs j)) : W.mem (linComb cs vs) := by
  induction k with
  | zero =>
    have h0 : linComb cs vs = vecZero := by funext i; rfl
    rw [h0]; exact W.zero_mem
  | succ k ih =>
    have hsplit : linComb cs vs = vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (vs ⟨0, Nat.zero_lt_succ k⟩))
        (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => vs j.succ)) := by
      funext i
      dsimp only [linComb, vecAdd, vecScale]
      exact finSum_succ (fun j => cs j * vs j i)
    rw [hsplit]
    exact W.add_mem _ _ (W.smul_mem _ _ (hvs _)) (ih _ _ (fun j => hvs j.succ))

private theorem steinitz_exchange {K : Type} [Field K] {d k m : Nat} :
    ∀ (vs : Fin k → Vec K d) (ws : Fin m → Vec K d),
      LinIndep vs → (∀ j, inSpan ws (vs j)) → k ≤ m := by
  intro vs
  induction k generalizing m with
  | zero => intro _ _ _; exact Nat.zero_le m
  | succ k ih =>
    intro ws hind hspan
    rcases hspan ⟨0, Nat.zero_lt_succ k⟩ with ⟨cs0, hcs0⟩
    have hv0_ne : vs ⟨0, Nat.zero_lt_succ k⟩ ≠ vecZero := by
      intro h0
      have h1 : linComb (stdBasis ⟨0, Nat.zero_lt_succ k⟩) vs = vecZero := by
        rw [linComb_stdBasis_coeff]; exact h0
      have h2 := hind _ h1 ⟨0, Nat.zero_lt_succ k⟩
      dsimp only [stdBasis] at h2
      rw [if_pos rfl] at h2
      exact one_ne_zero h2
    have hex_nz : ∃ r : Fin m, cs0 r ≠ 0 := by
      by_contra hno
      apply hv0_ne
      rw [← hcs0]
      funext i
      dsimp only [linComb, vecZero]
      rw [finSum_congr (fun r => by
        have hr : cs0 r = 0 := Classical.byContradiction (fun hne => hno ⟨r, hne⟩)
        rw [hr, zero_mul]), finSum_zero]
    rcases hex_nz with ⟨r₀, hr₀⟩
    cases m with
    | zero => exact Fin.elim0 r₀
    | succ m' =>
      -- Swap r₀ with 0 in ws, express ws r₀ in terms of vs 0 and remaining m' vectors
      let swap : Fin (m' + 1) → Fin (m' + 1) := fun r =>
        if r = r₀ then ⟨0, Nat.zero_lt_succ m'⟩
        else if r = ⟨0, Nat.zero_lt_succ m'⟩ then r₀
        else r
      have swap_inv : ∀ r, swap (swap r) = r := by
        intro r; dsimp only [swap]
        by_cases h1 : r = r₀
        · subst h1; rw [if_pos rfl]
          by_cases h0 : (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) = r
          · rw [if_pos h0, h0]
          · rw [if_neg h0, if_pos rfl]
        · by_cases h2 : r = ⟨0, Nat.zero_lt_succ m'⟩
          · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      let ws' : Fin m' → Vec K d := fun j => ws (swap j.succ)
      -- Express ws r₀ = (cs0 r₀)⁻¹ • vs 0 + linComb (...) ws'
      have hws_r0 : ∀ j : Fin k, ∃ (a : K) (bs : Fin m' → K),
          vs j.succ = vecAdd (vecScale a (vs ⟨0, Nat.zero_lt_succ k⟩)) (linComb bs ws') := by
        intro j
        rcases hspan j.succ with ⟨dj, hdj⟩
        let a := dj r₀ * (cs0 r₀)⁻¹
        let bs : Fin m' → K := fun l => dj (swap l.succ) - a * cs0 (swap l.succ)
        refine ⟨a, bs, ?_⟩
        funext i
        rw [← hdj, ← hcs0]
        dsimp only [linComb, vecAdd, vecScale, ws']
        have hsum1 : finSum (fun r => dj r * ws r i) =
            finSum (fun r => dj (swap r) * ws (swap r) i) :=
          (finSum_bij swap swap swap_inv swap_inv (fun r => dj r * ws r i)).symm
        have hsum2 : finSum (fun r => cs0 r * ws r i) =
            finSum (fun r => cs0 (swap r) * ws (swap r) i) :=
          (finSum_bij swap swap swap_inv swap_inv (fun r => cs0 r * ws r i)).symm
        rw [hsum1, hsum2, finSum_succ, finSum_succ]
        have hswap0 : swap ⟨0, Nat.zero_lt_succ m'⟩ = r₀ := by
          dsimp only [swap]
          by_cases h0 : (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) = r₀
          · rw [if_pos h0, h0]
          · rw [if_neg h0, if_pos rfl]
        rw [hswap0]
        have ha_mul : a * (cs0 r₀ * ws r₀ i) = dj r₀ * ws r₀ i := by
          dsimp only [a]; rw [← mul_assoc, mul_assoc (dj r₀), inv_mul_cancel₀ hr₀, mul_one]
        rw [mul_add, ha_mul, add_assoc]
        congr 1
        rw [← finSum_mul_left, ← finSum_add]
        apply finSum_congr
        intro l
        dsimp only [bs]
        rw [sub_mul, ← mul_assoc, add_sub_cancel]
      -- Construct modified vectors u_j = vs j.succ - a_j • vs 0 ∈ span ws'
      let a_fn : Fin k → K := fun j => Classical.choose (hws_r0 j)
      let us : Fin k → Vec K d := fun j => vecSub (vs j.succ) (vecScale (a_fn j) (vs ⟨0, Nat.zero_lt_succ k⟩))
      have hus_span : ∀ j, inSpan ws' (us j) := by
        intro j
        rcases Classical.choose_spec (hws_r0 j) with ⟨bs, hbs⟩
        refine ⟨bs, ?_⟩
        funext i
        have hi := congrFun hbs i
        dsimp only [us, vecSub, vecAdd, vecScale] at hi ⊢
        rw [hi, add_comm, add_sub_cancel_right]
      have hus_ind : LinIndep us := by
        intro cs hcs
        let cs_big : Fin (k + 1) → K := fun j =>
          if h0 : j.1 = 0 then -(finSum (fun l : Fin k => cs l * a_fn l))
          else cs ⟨j.1 - 1, by omega⟩
        have hbig : linComb cs_big vs = vecZero := by
          funext i
          dsimp only [linComb, vecZero]
          rw [finSum_succ]
          have h0_val : cs_big ⟨0, Nat.zero_lt_succ k⟩ = -(finSum (fun l : Fin k => cs l * a_fn l)) := by
            dsimp only [cs_big]; rw [dif_pos rfl]
          have hsucc_val : ∀ l : Fin k, cs_big l.succ = cs l := by
            intro l; dsimp only [cs_big]
            have hne : (l.succ : Fin (k + 1)).1 ≠ 0 := Nat.succ_ne_zero l.1
            rw [dif_neg hne]
            rfl
          have hsum_succ : finSum (fun l : Fin k => cs_big l.succ * vs l.succ i) =
              finSum (fun l : Fin k => cs l * vs l.succ i) :=
            finSum_congr (fun l => by rw [hsucc_val l])
          rw [h0_val, hsum_succ]
          have hcs_i := congrFun hcs i
          dsimp only [linComb, us, vecSub, vecScale, vecZero] at hcs_i
          have hsub : finSum (fun l : Fin k => cs l * (vs l.succ i - a_fn l * vs ⟨0, Nat.zero_lt_succ k⟩ i)) =
              finSum (fun l : Fin k => cs l * vs l.succ i) +
              -(finSum (fun l : Fin k => cs l * a_fn l)) * vs ⟨0, Nat.zero_lt_succ k⟩ i := by
            rw [neg_mul, ← finSum_mul_right]
            have hneg : -(finSum (fun l : Fin k => cs l * a_fn l * vs ⟨0, Nat.zero_lt_succ k⟩ i)) =
                finSum (fun l : Fin k => -(cs l * a_fn l * vs ⟨0, Nat.zero_lt_succ k⟩ i)) := by
              rw [← neg_one_mul, ← finSum_mul_left]
              exact finSum_congr (fun l => by rw [neg_one_mul])
            rw [hneg, ← finSum_add]
            exact finSum_congr (fun l => by rw [mul_sub, sub_eq_add_neg, mul_assoc])
          rw [add_comm, ← hsub, hcs_i]
        have hall := hind cs_big hbig
        intro j
        have hj := hall j.succ
        have hsucc_val : cs_big j.succ = cs j := by
          dsimp only [cs_big]
          have hne : (j.succ : Fin (k + 1)).1 ≠ 0 := Nat.succ_ne_zero j.1
          rw [dif_neg hne]
          rfl
        rw [hsucc_val] at hj
        exact hj
      have hkm' : k ≤ m' := ih us ws' hus_ind hus_span
      exact Nat.succ_le_succ hkm'

private theorem linIndep_le_dim {K : Type} [Field K] {d k : Nat} (vs : Fin k → Vec K d)
    (h : LinIndep vs) : k ≤ d :=
  steinitz_exchange vs (stdBasis (K := K) (d := d)) h (fun j => ⟨vs j, (vec_eq_linComb_stdBasis (vs j)).symm⟩)

private theorem finSum_snoc {K : Type} [Field K] {k : Nat} (f : Fin (k + 1) → K) :
    finSum f = finSum (fun j : Fin k => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) + f ⟨k, Nat.lt_succ_self k⟩ := by
  let rot : Fin (k + 1) → Fin (k + 1) := fun r =>
    if h : r.1 = 0 then ⟨k, Nat.lt_succ_self k⟩
    else ⟨r.1 - 1, by omega⟩
  let rotInv : Fin (k + 1) → Fin (k + 1) := fun r =>
    if h : r.1 < k then ⟨r.1 + 1, Nat.succ_lt_succ h⟩
    else ⟨0, Nat.zero_lt_succ k⟩
  have hrl : ∀ r, rotInv (rot r) = r := by
    intro r; apply Fin.ext; dsimp only [rot, rotInv]
    by_cases h0 : r.1 = 0
    · rw [dif_pos h0, dif_neg (Nat.lt_irrefl k)]; exact h0.symm
    · rw [dif_neg h0]
      have hlt : r.1 - 1 < k := by omega
      rw [dif_pos hlt]; dsimp only; omega
  have hrr : ∀ r, rot (rotInv r) = r := by
    intro r; apply Fin.ext; dsimp only [rot, rotInv]
    by_cases hlt : r.1 < k
    · rw [dif_pos hlt, dif_neg (Nat.succ_ne_zero r.1)]; dsimp only; omega
    · rw [dif_neg hlt, dif_pos rfl]; dsimp only; omega
  rw [← finSum_bij rot rotInv hrl hrr f, finSum_succ, add_comm]
  have h0 : rot ⟨0, Nat.zero_lt_succ k⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
    apply Fin.ext; dsimp only [rot]; rw [dif_pos rfl]
  have h1 : finSum (fun j : Fin k => f (rot j.succ)) =
      finSum (fun j : Fin k => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
    apply finSum_congr; intro j
    have hj : rot j.succ = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
      apply Fin.ext; dsimp only [rot, Fin.succ]; rw [dif_neg (Nat.succ_ne_zero j.1)]; dsimp only; omega
    rw [hj]
  rw [h0, h1]

private theorem linIndep_snoc {K : Type} [Field K] {d k : Nat}
    (vs : Fin k → Vec K d) (v : Vec K d) (hind : LinIndep vs) (hnot : ¬ inSpan vs v) :
    LinIndep (fun i : Fin (k + 1) => if h : i.1 < k then vs ⟨i.1, h⟩ else v) := by
  let vs' : Fin (k + 1) → Vec K d := fun i => if h : i.1 < k then vs ⟨i.1, h⟩ else v
  intro cs hcs
  have hlast : cs ⟨k, Nat.lt_succ_self k⟩ = 0 := by
    by_contra hnz
    apply hnot
    refine ⟨fun j => -(cs ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * (cs ⟨k, Nat.lt_succ_self k⟩)⁻¹), ?_⟩
    funext i
    have hi := congrFun hcs i
    dsimp only [linComb, vecZero] at hi ⊢
    rw [finSum_snoc] at hi
    have hrest : finSum (fun j : Fin k => cs ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * vs' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i) =
        finSum (fun j : Fin k => cs ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * vs j i) := by
      apply finSum_congr; intro j; dsimp only [vs']; rw [dif_pos j.2]
    rw [hrest, dif_neg (Nat.lt_irrefl k)] at hi
    have hmul := congrArg (fun x => x * (cs ⟨k, Nat.lt_succ_self k⟩)⁻¹) hi
    rw [zero_mul, add_mul, mul_comm (cs ⟨k, Nat.lt_succ_self k⟩), mul_assoc,
      mul_inv_cancel₀ hnz, mul_one] at hmul
    have hvi : v i = -(finSum (fun j : Fin k => cs ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * vs j i) *
        (cs ⟨k, Nat.lt_succ_self k⟩)⁻¹) := eq_neg_of_add_eq_zero_right hmul
    rw [hvi, ← neg_one_mul, ← finSum_mul_right, ← finSum_mul_left]
    apply finSum_congr; intro j
    rw [neg_one_mul, ← neg_mul, mul_assoc (-cs ⟨j.1, Nat.lt_succ_of_lt j.2⟩), mul_comm (cs ⟨k, Nat.lt_succ_self k⟩)⁻¹, ← mul_assoc, ← neg_mul, ← neg_mul]
  have hrest : linComb (fun j : Fin k => cs ⟨j.1, Nat.lt_succ_of_lt j.2⟩) vs = vecZero := by
    funext i
    have hi := congrFun hcs i
    dsimp only [linComb, vecZero] at hi ⊢
    rw [finSum_snoc, hlast, zero_mul, add_zero] at hi
    rw [← hi]
    apply finSum_congr; intro j; dsimp only [vs']; rw [dif_pos j.2]
  have hall := hind _ hrest
  intro r
  by_cases hr : r.1 < k
  · exact hall ⟨r.1, hr⟩
  · have hlt := r.2; have heq : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
    rw [heq]; exact hlast

private theorem exists_basis {K : Type} [Field K] {d : Nat} (W : VecSubspace K d) :
    ∃ (m : Nat) (vs : Fin m → Vec K d), m ≤ d ∧ LinIndep vs ∧
      (∀ v : Vec K d, W.mem v ↔ inSpan vs v) := by
  have step : ∀ (rem k : Nat) (vs : Fin k → Vec K d),
      k + rem = d → LinIndep vs → (∀ j, W.mem (vs j)) →
      ∃ (m : Nat) (bs : Fin m → Vec K d), m ≤ d ∧ LinIndep bs ∧
        (∀ v : Vec K d, W.mem v ↔ inSpan bs v) := by
    intro rem
    induction rem with
    | zero =>
      intro k vs hkd hind hmem
      refine ⟨k, vs, by omega, hind, fun v => ⟨fun hv => ?_, fun ⟨cs, hcs⟩ => hcs ▸ subspace_mem_linComb W cs vs hmem⟩⟩
      by_contra hnot
      have hle := linIndep_le_dim _ (linIndep_snoc vs v hind hnot)
      omega
    | succ rem ih =>
      intro k vs hkd hind hmem
      by_cases hall : ∀ v : Vec K d, W.mem v → inSpan vs v
      · exact ⟨k, vs, by omega, hind, fun v => ⟨hall v, fun ⟨cs, hcs⟩ => hcs ▸ subspace_mem_linComb W cs vs hmem⟩⟩
      · have hex : ∃ v : Vec K d, W.mem v ∧ ¬ inSpan vs v := by
          by_contra hno
          apply hall
          intro v hv
          exact Classical.byContradiction (fun hni => hno ⟨v, hv, hni⟩)
        rcases hex with ⟨v, hv_mem, hv_not⟩
        let vs' : Fin (k + 1) → Vec K d := fun i =>
          if h : i.1 < k then vs ⟨i.1, h⟩ else v
        have hmem' : ∀ i : Fin (k + 1), W.mem (vs' i) := by
          intro i; dsimp only [vs']
          by_cases h : i.1 < k
          · rw [dif_pos h]; exact hmem _
          · rw [dif_neg h]; exact hv_mem
        exact ih (k + 1) vs' (by omega) (linIndep_snoc vs v hind hv_not) hmem'
  exact step d 0 Fin.elim0 (Nat.zero_add d) (fun _ _ j => Fin.elim0 j) (fun j => Fin.elim0 j)

private theorem repIso_dim_eq {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} (e : RepIso ρ₁ ρ₂) : d₁ = d₂ := by
  have map_zero : e.toFun vecZero = vecZero := by
    have h := e.map_smul 0 vecZero
    rw [vecScale_zero, vecScale_zero] at h
    exact h
  have map_linComb : ∀ {k : Nat} (cs : Fin k → K) (vs : Fin k → Vec K d₁),
      e.toFun (linComb cs vs) = linComb cs (fun j => e.toFun (vs j)) := by
    intro k
    induction k with
    | zero =>
      intro cs vs
      have h1 : linComb cs vs = vecZero := by funext i; rfl
      have h2 : linComb cs (fun j => e.toFun (vs j)) = vecZero := by funext i; rfl
      rw [h1, h2, map_zero]
    | succ k ih =>
      intro cs vs
      have h1 : linComb cs vs = vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (vs ⟨0, Nat.zero_lt_succ k⟩))
          (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => vs j.succ)) := by
        funext i; exact finSum_succ (fun j => cs j * vs j i)
      have h2 : linComb cs (fun j => e.toFun (vs j)) =
          vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (e.toFun (vs ⟨0, Nat.zero_lt_succ k⟩)))
          (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => e.toFun (vs j.succ))) := by
        funext i; exact finSum_succ (fun j => cs j * e.toFun (vs j) i)
      rw [h1, e.map_add, e.map_smul, ih, ← h2]
  have hle1 : d₁ ≤ d₂ := by
    apply linIndep_le_dim (fun i : Fin d₁ => e.toFun (stdBasis i))
    intro cs hcs
    rw [← map_linComb] at hcs
    have h0 : linComb cs stdBasis = vecZero := by
      have h := congrArg e.invFun hcs
      rw [e.left_inv, ← map_zero, e.left_inv] at h
      exact h
    exact linIndep_stdBasis cs h0
  have inv_add : ∀ u v : Vec K d₂, e.invFun (vecAdd u v) = vecAdd (e.invFun u) (e.invFun v) := by
    intro u v
    have h : e.toFun (vecAdd (e.invFun u) (e.invFun v)) = vecAdd u v := by
      rw [e.map_add, e.right_inv, e.right_inv]
    rw [← h, e.left_inv]
  have inv_smul : ∀ (c : K) (v : Vec K d₂), e.invFun (vecScale c v) = vecScale c (e.invFun v) := by
    intro c v
    have h : e.toFun (vecScale c (e.invFun v)) = vecScale c v := by
      rw [e.map_smul, e.right_inv]
    rw [← h, e.left_inv]
  have eInv : RepIso ρ₂ ρ₁ :=
    { toFun := e.invFun
      invFun := e.toFun
      left_inv := e.right_inv
      right_inv := e.left_inv
      map_add := inv_add
      map_smul := inv_smul
      intertwine := fun g w => by
        have h := e.intertwine g (e.invFun w)
        rw [e.right_inv] at h
        rw [← h, e.left_inv] }
  have inv_zero : eInv.toFun vecZero = vecZero := by
    have h := eInv.map_smul 0 vecZero
    rw [vecScale_zero, vecScale_zero] at h
    exact h
  have inv_linComb : ∀ {k : Nat} (cs : Fin k → K) (vs : Fin k → Vec K d₂),
      eInv.toFun (linComb cs vs) = linComb cs (fun j => eInv.toFun (vs j)) := by
    intro k
    induction k with
    | zero =>
      intro cs vs
      have h1 : linComb cs vs = vecZero := by funext i; rfl
      have h2 : linComb cs (fun j => eInv.toFun (vs j)) = vecZero := by funext i; rfl
      rw [h1, h2, inv_zero]
    | succ k ih =>
      intro cs vs
      have h1 : linComb cs vs = vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (vs ⟨0, Nat.zero_lt_succ k⟩))
          (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => vs j.succ)) := by
        funext i; exact finSum_succ (fun j => cs j * vs j i)
      have h2 : linComb cs (fun j => eInv.toFun (vs j)) =
          vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (eInv.toFun (vs ⟨0, Nat.zero_lt_succ k⟩)))
          (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => eInv.toFun (vs j.succ))) := by
        funext i; exact finSum_succ (fun j => cs j * eInv.toFun (vs j) i)
      rw [h1, eInv.map_add, eInv.map_smul, ih, ← h2]
  have hle2 : d₂ ≤ d₁ := by
    apply linIndep_le_dim (fun i : Fin d₂ => eInv.toFun (stdBasis i))
    intro cs hcs
    rw [← inv_linComb] at hcs
    have h0 : linComb cs stdBasis = vecZero := by
      have h := congrArg eInv.invFun hcs
      rw [eInv.left_inv, ← inv_zero, eInv.left_inv] at h
      exact h
    exact linIndep_stdBasis cs h0
  exact Nat.le_antisymm hle1 hle2

-- ============================================================================
-- Section 2: Representation Toolkit, Schur's Lemma, and Induced Representations
-- ============================================================================

private structure LinMap (K : Type) [Field K] (d₁ d₂ : Nat) where
  toFun : Vec K d₁ → Vec K d₂
  map_add : ∀ u v, toFun (vecAdd u v) = vecAdd (toFun u) (toFun v)
  map_smul : ∀ c v, toFun (vecScale c v) = vecScale c (toFun v)

private theorem linMap_zero {K : Type} [Field K] {d₁ d₂ : Nat} (f : LinMap K d₁ d₂) :
    f.toFun vecZero = vecZero := by
  have h := f.map_smul 0 vecZero
  rw [vecScale_zero, vecScale_zero] at h
  exact h

private theorem linMap_sub {K : Type} [Field K] {d₁ d₂ : Nat} (f : LinMap K d₁ d₂) (u v : Vec K d₁) :
    f.toFun (vecSub u v) = vecSub (f.toFun u) (f.toFun v) := by
  rw [vecSub_eq_add_neg, f.map_add, f.map_smul, ← vecSub_eq_add_neg]

private theorem linMap_linComb {K : Type} [Field K] {d₁ d₂ k : Nat} (f : LinMap K d₁ d₂)
    (cs : Fin k → K) (vs : Fin k → Vec K d₁) :
    f.toFun (linComb cs vs) = linComb cs (fun j => f.toFun (vs j)) := by
  induction k with
  | zero =>
    have h1 : linComb cs vs = vecZero := by funext i; rfl
    have h2 : linComb cs (fun j => f.toFun (vs j)) = vecZero := by funext i; rfl
    rw [h1, h2, linMap_zero]
  | succ k ih =>
    have h1 : linComb cs vs = vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (vs ⟨0, Nat.zero_lt_succ k⟩))
        (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => vs j.succ)) := by
      funext i; exact finSum_succ (fun j => cs j * vs j i)
    have h2 : linComb cs (fun j => f.toFun (vs j)) =
        vecAdd (vecScale (cs ⟨0, Nat.zero_lt_succ k⟩) (f.toFun (vs ⟨0, Nat.zero_lt_succ k⟩)))
        (linComb (fun j : Fin k => cs j.succ) (fun j : Fin k => f.toFun (vs j.succ))) := by
      funext i; exact finSum_succ (fun j => cs j * f.toFun (vs j) i)
    rw [h1, f.map_add, f.map_smul, ih, ← h2]

private def repIso_refl {K G : Type} [Field K] {n d : Nat} {grp : FinGrp G n}
    (ρ : MatRep K grp d) : RepIso ρ ρ where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  intertwine _ _ := rfl

private def repIso_symm {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} (e : RepIso ρ₁ ρ₂) : RepIso ρ₂ ρ₁ where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_add u v := by
    have h : e.toFun (vecAdd (e.invFun u) (e.invFun v)) = vecAdd u v := by
      rw [e.map_add, e.right_inv, e.right_inv]
    rw [← h, e.left_inv]
  map_smul c v := by
    have h : e.toFun (vecScale c (e.invFun v)) = vecScale c v := by
      rw [e.map_smul, e.right_inv]
    rw [← h, e.left_inv]
  intertwine g w := by
    have h := e.intertwine g (e.invFun w)
    rw [e.right_inv] at h
    rw [← h, e.left_inv]

private def repIso_trans {K G : Type} [Field K] {n d₁ d₂ d₃ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} {ρ₃ : MatRep K grp d₃}
    (e₁ : RepIso ρ₁ ρ₂) (e₂ : RepIso ρ₂ ρ₃) : RepIso ρ₁ ρ₃ where
  toFun v := e₂.toFun (e₁.toFun v)
  invFun w := e₁.invFun (e₂.invFun w)
  left_inv v := by rw [e₂.left_inv, e₁.left_inv]
  right_inv w := by rw [e₁.right_inv, e₂.right_inv]
  map_add u v := by rw [e₁.map_add, e₂.map_add]
  map_smul c v := by rw [e₁.map_smul, e₂.map_smul]
  intertwine g v := by rw [e₁.intertwine, e₂.intertwine]

private theorem repIso_irred {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} (e : RepIso ρ₁ ρ₂)
    (h₁ : IsIrred ρ₁) : IsIrred ρ₂ := by
  have hd : d₁ = d₂ := repIso_dim_eq e
  refine ⟨hd ▸ h₁.1, ?_⟩
  intro W hW
  have eInv := repIso_symm e
  let W₁ : VecSubspace K d₁ :=
    { mem := fun v => W.mem (e.toFun v)
      zero_mem := by
        have h0 : e.toFun vecZero = vecZero := by
          have h := e.map_smul 0 vecZero; rw [vecScale_zero, vecScale_zero] at h; exact h
        rw [h0]; exact W.zero_mem
      add_mem := fun u v hu hv => by rw [e.map_add]; exact W.add_mem _ _ hu hv
      smul_mem := fun c v hv => by rw [e.map_smul]; exact W.smul_mem _ _ hv }
  have hW₁ : IsGInvSubspace ρ₁ W₁ := fun g v hv => by
    dsimp only [W₁] at hv ⊢
    rw [e.intertwine]; exact hW g _ hv
  rcases h₁.2 W₁ hW₁ with hzero | htop
  · left
    intro w hw
    have h1 : W₁.mem (e.invFun w) := by dsimp only [W₁]; rw [e.right_inv]; exact hw
    have h2 : e.invFun w = vecZero := hzero _ h1
    have h0 : e.toFun vecZero = vecZero := by
      have h := e.map_smul 0 vecZero; rw [vecScale_zero, vecScale_zero] at h; exact h
    rw [← e.right_inv w, h2, h0]
  · right
    intro w
    have h1 := htop (e.invFun w)
    dsimp only [W₁] at h1
    rw [e.right_inv] at h1
    exact h1

-- Schur's Lemma (intertwiner between irreducibles is either 0 or an isomorphism)
private theorem schur_iso {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂}
    (h₁ : IsIrred ρ₁) (h₂ : IsIrred ρ₂)
    (f : LinMap K d₁ d₂)
    (hint : ∀ g v, f.toFun (matVec (ρ₁.mat g) v) = matVec (ρ₂.mat g) (f.toFun v))
    (hnz : ∃ v : Vec K d₁, f.toFun v ≠ vecZero) :
    Nonempty (RepIso ρ₁ ρ₂) := by
  let kerW : VecSubspace K d₁ :=
    { mem := fun v => f.toFun v = vecZero
      zero_mem := linMap_zero f
      add_mem := fun u v hu hv => by rw [f.map_add, hu, hv, vecAdd_zero]
      smul_mem := fun c v hv => by rw [f.map_smul, hv]; funext i; exact mul_zero c }
  have hker_inv : IsGInvSubspace ρ₁ kerW := fun g v hv => by
    dsimp only [kerW] at hv ⊢
    rw [hint, hv, matVec_zero]
  have hinj : Function.Injective f.toFun := by
    rcases h₁.2 kerW hker_inv with h0 | htop
    · intro u v huv
      have hsub : f.toFun (vecSub u v) = vecZero := by
        rw [linMap_sub, huv, vecSub_self]
      exact (vecSub_eq_zero_iff u v).mp (h0 _ hsub)
    · rcases hnz with ⟨v, hv⟩
      exact False.elim (hv (htop v))
  let imW : VecSubspace K d₂ :=
    { mem := fun w => ∃ v : Vec K d₁, f.toFun v = w
      zero_mem := ⟨vecZero, linMap_zero f⟩
      add_mem := fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨vecAdd u v, by rw [f.map_add, hu, hv]⟩
      smul_mem := fun c _ ⟨v, hv⟩ => ⟨vecScale c v, by rw [f.map_smul, hv]⟩ }
  have him_inv : IsGInvSubspace ρ₂ imW := fun g _ ⟨v, hv⟩ =>
    ⟨matVec (ρ₁.mat g) v, by rw [hint, hv]⟩
  have hsurj : Function.Surjective f.toFun := by
    rcases h₂.2 imW him_inv with h0 | htop
    · rcases hnz with ⟨v, hv⟩
      exact False.elim (hv (h0 (f.toFun v) ⟨v, rfl⟩))
    · exact htop
  let invF : Vec K d₂ → Vec K d₁ := fun w => Classical.choose (hsurj w)
  have hright : ∀ w, f.toFun (invF w) = w := fun w => Classical.choose_spec (hsurj w)
  have hleft : ∀ v, invF (f.toFun v) = v := fun v => hinj (hright (f.toFun v))
  exact ⟨{
    toFun := f.toFun
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_add := f.map_add
    map_smul := f.map_smul
    intertwine := hint
  }⟩

-- Schur's Lemma (endomorphisms of an irreducible rep are scalars)
private theorem schur_end {K G : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n d : Nat} {grp : FinGrp G n} {ρ : MatRep K grp d}
    (hirr : IsIrred ρ) (A : Mat K d)
    (hcomm : ∀ g : G, matMul A (ρ.mat g) = matMul (ρ.mat g) A) :
    ∃ lam : K, ∀ v : Vec K d, matVec A v = vecScale lam v := by
  rcases hK.has_eigenvalue hirr.1 A with ⟨lam, v₀, hv₀_ne, hv₀_eig⟩
  let E : VecSubspace K d :=
    { mem := fun v => matVec A v = vecScale lam v
      zero_mem := by rw [matVec_zero]; funext i; exact (mul_zero lam).symm
      add_mem := fun u v hu hv => by rw [matVec_add, hu, hv, vecScale_add]
      smul_mem := fun c v hv => by rw [matVec_smul, hv, vecScale_mul, mul_comm c lam, ← vecScale_mul] }
  have hE_inv : IsGInvSubspace ρ E := fun g v hv => by
    dsimp only [E] at hv ⊢
    rw [← matVec_mul, hcomm g, matVec_mul, hv, matVec_smul]
  rcases hirr.2 E hE_inv with h0 | htop
  · exact False.elim (hv₀_ne (h0 v₀ hv₀_eig))
  · exact ⟨lam, htop⟩

-- Subrepresentation on a G-invariant subspace with a given basis
private theorem subRep_of_basis {K G : Type} [Field K] {n d m : Nat} {grp : FinGrp G n}
    (ρ : MatRep K grp d) (W : VecSubspace K d) (hW : IsGInvSubspace ρ W)
    (vs : Fin m → Vec K d) (hind : LinIndep vs) (hspan : ∀ v, W.mem v ↔ inSpan vs v) :
    ∃ (ρW : MatRep K grp m),
      (∀ (g : G) (cs : Vec K m),
        linComb (matVec (ρW.mat g) cs) vs = matVec (ρ.mat g) (linComb cs vs)) := by
  have hcoord : ∀ (g : G) (j : Fin m), ∃ cs : Fin m → K,
      linComb cs vs = matVec (ρ.mat g) (vs j) := by
    intro g j
    have hj_mem : W.mem (vs j) := (hspan (vs j)).mpr ⟨stdBasis j, linComb_stdBasis_coeff vs j⟩
    exact (hspan _).mp (hW g (vs j) hj_mem)
  let M : G → Mat K m := fun g i j => Classical.choose (hcoord g j) i
  have hM_col : ∀ (g : G) (j : Fin m), linComb (fun i => M g i j) vs = matVec (ρ.mat g) (vs j) :=
    fun g j => Classical.choose_spec (hcoord g j)
  have hM_vec : ∀ (g : G) (cs : Vec K m),
      linComb (matVec (M g) cs) vs = matVec (ρ.mat g) (linComb cs vs) := by
    intro g cs
    rw [matVec_linComb]
    have h1 : linComb cs (fun j => matVec (ρ.mat g) (vs j)) =
        linComb cs (fun j => linComb (fun i => M g i j) vs) := by
      congr 1; funext j; exact (hM_col g j).symm
    rw [h1, linComb_comp]
    congr 1; funext i
    dsimp only [matVec]
    exact finSum_congr (fun j => mul_comm _ _)
  have hunique : ∀ c₁ c₂ : Vec K m, linComb c₁ vs = linComb c₂ vs → c₁ = c₂ := by
    intro c₁ c₂ h
    have h0 : linComb (fun i => c₁ i - c₂ i) vs = vecZero := by
      funext r
      have hr := congrFun h r
      dsimp only [linComb, vecZero] at hr ⊢
      have hsub : finSum (fun j => (c₁ j - c₂ j) * vs j r) =
          finSum (fun j => c₁ j * vs j r) - finSum (fun j => c₂ j * vs j r) := by
        rw [sub_eq_add_neg, ← neg_one_mul, ← finSum_mul_left, ← finSum_add]
        exact finSum_congr (fun j => by rw [sub_mul, sub_eq_add_neg, neg_one_mul])
      rw [hsub, hr, sub_self]
    funext i
    exact sub_eq_zero.mp (hind _ h0 i)
  have hmap_one : M grp.one = matId m := by
    apply mat_eq_of_matVec_eq
    intro cs
    apply hunique
    rw [hM_vec, ρ.map_one, matVec_id, matVec_id]
  have hmap_mul : ∀ g h : G, M (grp.mul g h) = matMul (M g) (M h) := by
    intro g h
    apply mat_eq_of_matVec_eq
    intro cs
    apply hunique
    rw [hM_vec, ρ.map_mul, matVec_mul, matVec_mul, hM_vec, hM_vec]
  exact ⟨⟨M, hmap_one, hmap_mul⟩, hM_vec⟩

-- Minimal nonzero invariant subspace yields an irreducible subrepresentation
private theorem exists_irred_subrep {K G : Type} [Field K] {n d : Nat} {grp : FinGrp G n}
    (ρ : MatRep K grp d) (hd : 1 ≤ d) :
    ∃ (m : Nat) (ρW : MatRep K grp m) (f : LinMap K m d),
      IsIrred ρW ∧ Function.Injective f.toFun ∧
      (∀ g v, f.toFun (matVec (ρW.mat g) v) = matVec (ρ.mat g) (f.toFun v)) := by
  -- Strong induction on d
  have hgen : ∀ (bound : Nat) {d : Nat} (ρ : MatRep K grp d),
      1 ≤ d → d ≤ bound →
      ∃ (m : Nat) (ρW : MatRep K grp m) (f : LinMap K m d),
        IsIrred ρW ∧ Function.Injective f.toFun ∧
        (∀ g v, f.toFun (matVec (ρW.mat g) v) = matVec (ρ.mat g) (f.toFun v)) := by
    intro bound
    induction bound with
    | zero => intro d _ hd hle; omega
    | succ bound ih =>
      intro d ρ hd hle
      by_cases hirr : IsIrred ρ
      · exact ⟨d, ρ, ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩, hirr, fun _ _ h => h, fun _ _ => rfl⟩
      · -- There exists a proper nonzero G-invariant subspace W
        have hexW : ∃ W : VecSubspace K d, IsGInvSubspace ρ W ∧
            (∃ v, W.mem v ∧ v ≠ vecZero) ∧ (∃ v, ¬ W.mem v) := by
          by_contra hno
          apply hirr
          refine ⟨hd, fun W hW => ?_⟩
          by_cases h0 : ∀ v, W.mem v → v = vecZero
          · exact Or.inl h0
          · right
            by_contra hnot_all
            have h1 : ∃ v, W.mem v ∧ v ≠ vecZero := by
              by_contra h1'; apply h0; intro v hv
              exact Classical.byContradiction (fun hne => h1' ⟨v, hv, hne⟩)
            have h2 : ∃ v, ¬ W.mem v := by
              by_contra h2'; apply hnot_all; intro v
              exact Classical.byContradiction (fun hnm => h2' ⟨v, hnm⟩)
            exact hno ⟨W, hW, h1, h2⟩
        rcases hexW with ⟨W, hW_inv, ⟨v₀, hv₀_mem, hv₀_ne⟩, ⟨v₁, hv₁_not⟩⟩
        rcases exists_basis W with ⟨m, vs, hm_le, hind, hspan⟩
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          subst hm_eq
          rcases (hspan v₀).mp hv₀_mem with ⟨cs, hcs⟩
          have hzero : linComb cs vs = vecZero := by funext i; rfl
          rw [hzero] at hcs
          exact hv₀_ne hcs.symm
        have hm_lt : m < d := by
          by_contra hm_ge
          have hm_eq : m = d := by omega
          have hnot_span : ¬ inSpan vs v₁ := fun hs => hv₁_not ((hspan v₁).mpr hs)
          have hle' := linIndep_le_dim _ (linIndep_snoc vs v₁ hind hnot_span)
          omega
        rcases subRep_of_basis ρ W hW_inv vs hind hspan with ⟨ρW, hρW⟩
        rcases ih ρW hm_pos (by omega) with ⟨k, ρK, fK, hK_irr, hK_inj, hK_int⟩
        let ι : LinMap K m d :=
          { toFun := fun cs => linComb cs vs
            map_add := fun u v => (linComb_add u v vs).symm
            map_smul := fun c v => (linComb_smul c v vs).symm }
        have hι_inj : Function.Injective ι.toFun := by
          intro c₁ c₂ h
          have h0 : linComb (fun i => c₁ i - c₂ i) vs = vecZero := by
            funext r
            have hr := congrFun h r
            dsimp only [ι, linComb, vecZero] at hr ⊢
            have hsub : finSum (fun j => (c₁ j - c₂ j) * vs j r) =
                finSum (fun j => c₁ j * vs j r) - finSum (fun j => c₂ j * vs j r) := by
              rw [sub_eq_add_neg, ← neg_one_mul, ← finSum_mul_left, ← finSum_add]
              exact finSum_congr (fun j => by rw [sub_mul, sub_eq_add_neg, neg_one_mul])
            rw [hsub, hr, sub_self]
          funext i
          exact sub_eq_zero.mp (hind _ h0 i)
        let fComp : LinMap K k d :=
          { toFun := fun x => ι.toFun (fK.toFun x)
            map_add := fun u v => by rw [fK.map_add, ι.map_add]
            map_smul := fun c v => by rw [fK.map_smul, ι.map_smul] }
        refine ⟨k, ρK, fComp, hK_irr, fun _ _ h => hK_inj (hι_inj h), ?_⟩
        intro g v
        dsimp only [fComp, ι]
        rw [hK_int g v, hρW g (fK.toFun v)]
  exact hgen d ρ hd (Nat.le_refl d)

-- Induced representation `indRep H T χ : MatRep K grp m`
private def indRep {K G : Type} [Field K] {n m : Nat} {grp : FinGrp G n}
    (H : Subgroup grp) (T : Transversal H m) (χ : LinearChar K H) : MatRep K grp m where
  mat := indMat H T χ
  map_one := by
    funext i j
    dsimp only [indMat, matId]
    rw [grp.one_mul]
    have hu := T.unique j grp.one H.one_mem
    rw [grp.mul_one] at hu
    rw [hu.1, hu.2, χ.val_one]
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  map_mul g₁ g₂ := by
    funext i j
    dsimp only [indMat, matMul]
    let k₀ := T.idx (grp.mul g₂ (T.rep j))
    let h₂ := T.sub (grp.mul g₂ (T.rep j))
    have hh₂ : H.mem h₂ := T.sub_mem _
    have hd₂ : grp.mul g₂ (T.rep j) = grp.mul (T.rep k₀) h₂ := T.decomp _
    let i₀ := T.idx (grp.mul g₁ (T.rep k₀))
    let h₁ := T.sub (grp.mul g₁ (T.rep k₀))
    have hh₁ : H.mem h₁ := T.sub_mem _
    have hd₁ : grp.mul g₁ (T.rep k₀) = grp.mul (T.rep i₀) h₁ := T.decomp _
    have hcomp : grp.mul (grp.mul g₁ g₂) (T.rep j) = grp.mul (T.rep i₀) (grp.mul h₁ h₂) := by
      rw [grp.mul_assoc, hd₂, ← grp.mul_assoc, hd₁, grp.mul_assoc]
    have hu := T.unique i₀ (grp.mul h₁ h₂) (H.mul_mem h₁ h₂ hh₁ hh₂)
    rw [← hcomp] at hu
    rw [finSum_single k₀ (fun k =>
      (if T.idx (grp.mul g₁ (T.rep k)) = i then χ.val (T.sub (grp.mul g₁ (T.rep k))) else 0) *
      (if T.idx (grp.mul g₂ (T.rep j)) = k then χ.val (T.sub (grp.mul g₂ (T.rep j))) else 0))]
    · rw [if_pos rfl, hu.1, hu.2, χ.val_mul h₁ h₂ hh₁ hh₂]
      by_cases hi : i₀ = i
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, zero_mul]
    · intro k hk
      have hne : T.idx (grp.mul g₂ (T.rep j)) ≠ k := fun heq => hk heq.symm
      rw [if_neg hne, mul_zero]

private theorem indRep_stdBasis {K G : Type} [Field K] {n m : Nat} {grp : FinGrp G n}
    (H : Subgroup grp) (T : Transversal H m) (χ : LinearChar K H)
    (g : G) (j : Fin m) :
    matVec ((indRep H T χ).mat g) (stdBasis j) =
    vecScale (χ.val (T.sub (grp.mul g (T.rep j)))) (stdBasis (T.idx (grp.mul g (T.rep j)))) := by
  funext i
  rw [matVec_stdBasis]
  dsimp only [indRep, indMat, vecScale, stdBasis]
  by_cases h : T.idx (grp.mul g (T.rep j)) = i
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]

-- Pillar 1(f): Index Divisibility Obstruction
private theorem part1_irred_index {K G : Type} [Field K] {n d : Nat}
    (grpG : FinGrp G n) (ρ : MatRep K grpG d)
    (hM : IsMGroup K grpG) (hirr : IsIrred ρ) :
    ∃ H : Subgroup grpG, Nonempty (Transversal H d) := by
  rcases hM d ρ hirr with ⟨H, m, T, χ, ρ_ind, _, ⟨e⟩⟩
  have hdm : d = m := repIso_dim_eq e
  subst hdm
  exact ⟨H, ⟨T⟩⟩

-- Pillar 1(c): Every finite abelian group is an M-group
private theorem part1_abelian {K G : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n : Nat} (grpG : FinGrp G n) (hab : IsAbelian grpG) : IsMGroup K grpG := by
  intro d ρ hirr
  have hcomm : ∀ g h : G, matMul (ρ.mat g) (ρ.mat h) = matMul (ρ.mat h) (ρ.mat g) := by
    intro g h; rw [← ρ.map_mul, ← ρ.map_mul, hab g h]
  have hscal : ∀ g : G, ∃ lam : K, ∀ v : Vec K d, matVec (ρ.mat g) v = vecScale lam v :=
    fun g => schur_end hK hirr (ρ.mat g) (hcomm g)
  let lam : G → K := fun g => Classical.choose (hscal g)
  have hlam : ∀ g v, matVec (ρ.mat g) v = vecScale (lam g) v :=
    fun g => Classical.choose_spec (hscal g)
  -- Every 1-dimensional subspace is G-invariant, so d = 1
  let e0 : Vec K d := stdBasis ⟨0, hirr.1⟩
  let W0 : VecSubspace K d :=
    { mem := fun v => ∃ c : K, v = vecScale c e0
      zero_mem := ⟨0, (vecScale_zero e0).symm⟩
      add_mem := fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, vecAdd_scale]⟩
      smul_mem := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, vecScale_mul]⟩ }
  have hW0_inv : IsGInvSubspace ρ W0 := fun g _ ⟨c, hc⟩ =>
    ⟨lam g * c, by rw [hc, hlam, vecScale_mul]⟩
  have hd1 : d = 1 := by
    rcases hirr.2 W0 hW0_inv with h0 | htop
    · have he0_mem : W0.mem e0 := ⟨1, (vecScale_one e0).symm⟩
      have h1 := congrFun (h0 e0 he0_mem) ⟨0, hirr.1⟩
      dsimp only [e0, stdBasis, vecZero] at h1
      rw [if_pos rfl] at h1
      exact False.elim (one_ne_zero h1)
    · have hle := steinitz_exchange (stdBasis (K := K) (d := d)) (fun _ : Fin 1 => e0)
        linIndep_stdBasis (fun j => by
          rcases htop (stdBasis j) with ⟨c, hc⟩
          exact ⟨fun _ => c, by funext i; dsimp only [linComb]; rw [finSum_succ]; change c * e0 i + 0 = _; rw [add_zero]; exact (congrFun hc i).symm⟩)
      have hd_pos := hirr.1; omega
  -- Construct trivial subgroup H = G, m = 1, χ = lam
  let Htop : Subgroup grpG :=
    { mem := fun _ => True
      one_mem := trivial
      mul_mem := fun _ _ _ _ => trivial
      inv_mem := fun _ _ => trivial }
  let Ttop : Transversal Htop 1 :=
    { rep := fun _ => grpG.one
      idx := fun _ => ⟨0, by decide⟩
      sub := fun g => g
      sub_mem := fun _ => trivial
      decomp := fun g => (grpG.one_mul g).symm
      unique := fun i h _ => ⟨Fin.ext (by have := i.2; omega), grpG.one_mul h⟩ }
  have hlam_one : lam grpG.one = 1 := by
    have h1 := congrFun (hlam grpG.one e0) ⟨0, hirr.1⟩
    rw [ρ.map_one, matVec_id] at h1
    dsimp only [vecScale, e0, stdBasis] at h1
    rw [if_pos rfl, mul_one] at h1
    exact h1.symm
  have hlam_mul : ∀ a b : G, lam (grpG.mul a b) = lam a * lam b := by
    intro a b
    have h1 := congrFun (hlam (grpG.mul a b) e0) ⟨0, hirr.1⟩
    rw [ρ.map_mul, matVec_mul, hlam b e0, hlam a, vecScale_mul] at h1
    dsimp only [vecScale, e0, stdBasis] at h1
    rw [if_pos rfl, mul_one, mul_one] at h1
    exact h1.symm
  let χ : LinearChar K Htop :=
    { val := lam
      val_one := hlam_one
      val_mul := fun a b _ _ => hlam_mul a b }
  refine ⟨Htop, 1, Ttop, χ, indRep Htop Ttop χ, fun _ => rfl, ⟨?_⟩⟩
  refine
    { toFun := fun v _ => v ⟨0, hirr.1⟩
      invFun := fun w i => w ⟨0, by decide⟩
      left_inv := fun v => by
        funext i
        have hi : i = ⟨0, hirr.1⟩ := Fin.ext (by have := i.2; omega)
        rw [hi]
      right_inv := fun w => by
        funext i
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
        rw [hi]
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      intertwine := fun g v => by
        funext i
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
        subst hi
        rw [hlam g v]
        dsimp only [vecScale, indRep, indMat, matVec, Ttop, χ]
        rw [finSum_succ]
        change lam g * v ⟨0, hirr.1⟩ =
          (if (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩ then lam (grpG.mul g grpG.one) else 0) *
            v ⟨0, hirr.1⟩ + 0
        rw [if_pos rfl, grpG.mul_one, add_zero] }

-- Pillar 1(a): Quotient closure of M-groups
private theorem part1_quotient {K G H : Type} [Field K] {n m : Nat}
    (grpG : FinGrp G n) (grpH : FinGrp H m) (f : GrpHom grpG grpH)
    (hsurj : IsGrpSurj f) (hM : IsMGroup K grpG) : IsMGroup K grpH := by
  intro d ρ hirr
  let ρG : MatRep K grpG d :=
    { mat := fun g => ρ.mat (f.toFun g)
      map_one := by rw [f.map_one, ρ.map_one]
      map_mul := fun a b => by rw [f.map_mul, ρ.map_mul] }
  have hirrG : IsIrred ρG := by
    refine ⟨hirr.1, fun W hW => hirr.2 W ?_⟩
    intro h v hv
    rcases hsurj h with ⟨g, rfl⟩
    exact hW g v hv
  rcases hM d ρG hirrG with ⟨SG, idx, TG, χG, ρ_ind, hρ_ind, ⟨e⟩⟩
  -- Every k ∈ ker f acts as identity on ρG, hence on ρ_ind = indRep SG TG χG
  have hker_fix : ∀ k : G, f.toFun k = grpH.one →
      ∀ j : Fin idx, TG.idx (grpG.mul k (TG.rep j)) = j ∧
        χG.val (TG.sub (grpG.mul k (TG.rep j))) = 1 := by
    intro k hk j
    have hact : matVec (ρ_ind.mat k) (stdBasis j) = stdBasis j := by
      have h1 := e.intertwine k (e.invFun (stdBasis j))
      rw [e.right_inv] at h1
      have h2 : ρG.mat k = matId d := by dsimp only [ρG]; rw [hk, ρ.map_one]
      rw [h2, matVec_id, e.right_inv] at h1
      exact h1.symm
    rw [hρ_ind k] at hact
    have hstd := indRep_stdBasis SG TG χG k j
    dsimp only [indRep] at hstd
    rw [hstd] at hact
    let i₀ := TG.idx (grpG.mul k (TG.rep j))
    let c₀ := χG.val (TG.sub (grpG.mul k (TG.rep j)))
    have hval := congrFun hact j
    dsimp only [vecScale, stdBasis] at hval
    rw [if_pos rfl] at hval
    by_cases hij : j = i₀
    · rw [if_pos hij, mul_one] at hval
      exact ⟨hij.symm, hval⟩
    · rw [if_neg hij, mul_zero] at hval
      exact False.elim (zero_ne_one hval)
  -- Therefore ker f ⊆ SG and χG(k) = 1 for all k ∈ ker f
  have hker_sub : ∀ k : G, f.toFun k = grpH.one → SG.mem k ∧ χG.val k = 1 := by
    intro k hk
    -- Let j0 = TG.idx 1, so 1 = TG.rep j0 * h0 with h0 ∈ SG
    have hd1 : grpG.one = grpG.mul (TG.rep (TG.idx grpG.one)) (TG.sub grpG.one) := TG.decomp grpG.one
    let r0 := TG.rep (TG.idx grpG.one)
    let h0 := TG.sub grpG.one
    have hh0 : SG.mem h0 := TG.sub_mem grpG.one
    have hr0_inv : r0 = grpG.inv h0 := by
      apply grp_mul_right_cancel grpG (c := h0)
      rw [grpG.mul_left_inv]; exact hd1.symm
    -- Conjugate k' = r0 * k * r0⁻¹ is also in ker f
    let k' := grpG.mul (grpG.mul r0 k) (grpG.inv r0)
    have hk' : f.toFun k' = grpH.one := by
      dsimp only [k']
      rw [f.map_mul, f.map_mul, hk, grpH.mul_one, grpHom_inv, grpH.mul_right_inv]
    have hfix := hker_fix k' hk' (TG.idx grpG.one)
    have hmul_eq : grpG.mul k' r0 = grpG.mul r0 k := by
      dsimp only [k']
      rw [grpG.mul_assoc, grpG.mul_left_inv, grpG.mul_one]
    have hd_k' := TG.decomp (grpG.mul k' r0)
    rw [hfix.1] at hd_k'
    have hsub_eq : TG.sub (grpG.mul k' r0) = k := by
      apply grp_mul_left_cancel grpG (a := r0)
      rw [← hmul_eq]; exact hd_k'.symm
    rw [hsub_eq] at hfix
    exact ⟨hsub_eq ▸ TG.sub_mem (grpG.mul k' r0), hfix.2⟩
  -- Image subgroup SH = f(SG) ≤ H
  let SH : Subgroup grpH :=
    { mem := fun h => ∃ g : G, SG.mem g ∧ f.toFun g = h
      one_mem := ⟨grpG.one, SG.one_mem, f.map_one⟩
      mul_mem := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨grpG.mul a b, SG.mul_mem a b ha hb, f.map_mul a b⟩
      inv_mem := by rintro _ ⟨a, ha, rfl⟩; exact ⟨grpG.inv a, SG.inv_mem a ha, grpHom_inv f a⟩ }
  -- Well-definedness of TG.idx and χG on fibers of f
  have hfiber : ∀ g₁ g₂ : G, f.toFun g₁ = f.toFun g₂ →
      TG.idx g₁ = TG.idx g₂ ∧ χG.val (TG.sub g₁) = χG.val (TG.sub g₂) := by
    intro g₁ g₂ hfeq
    let k := grpG.mul g₁ (grpG.inv g₂)
    have hk : f.toFun k = grpH.one := by
      dsimp only [k]; rw [f.map_mul, grpHom_inv, hfeq, grpH.mul_right_inv]
    have hfix := hker_fix k hk (TG.idx g₂)
    have hg1 : g₁ = grpG.mul (grpG.mul k (TG.rep (TG.idx g₂))) (TG.sub g₂) := by
      rw [grpG.mul_assoc, ← TG.decomp g₂]
      dsimp only [k]
      rw [grpG.mul_assoc, grpG.mul_left_inv, grpG.mul_one]
    have hd_kr := TG.decomp (grpG.mul k (TG.rep (TG.idx g₂)))
    rw [hfix.1] at hd_kr
    have hg1' : g₁ = grpG.mul (TG.rep (TG.idx g₂)) (grpG.mul (TG.sub (grpG.mul k (TG.rep (TG.idx g₂)))) (TG.sub g₂)) := by
      calc g₁ = grpG.mul (grpG.mul k (TG.rep (TG.idx g₂))) (TG.sub g₂) := hg1
        _ = grpG.mul (grpG.mul (TG.rep (TG.idx g₂)) (TG.sub (grpG.mul k (TG.rep (TG.idx g₂))))) (TG.sub g₂) := by rw [← hd_kr]
        _ = grpG.mul (TG.rep (TG.idx g₂)) (grpG.mul (TG.sub (grpG.mul k (TG.rep (TG.idx g₂)))) (TG.sub g₂)) := grpG.mul_assoc _ _ _
    have hu := TG.unique (TG.idx g₂)
      (grpG.mul (TG.sub (grpG.mul k (TG.rep (TG.idx g₂)))) (TG.sub g₂))
      (SG.mul_mem _ _ (TG.sub_mem _) (TG.sub_mem _))
    rw [← hg1'] at hu
    refine ⟨hu.1, ?_⟩
    rw [hu.2, χG.val_mul _ _ (TG.sub_mem _) (TG.sub_mem _), hfix.2, one_mul]
  let sec : H → G := fun h => Classical.choose (hsurj h)
  have hsec : ∀ h : H, f.toFun (sec h) = h := fun h => Classical.choose_spec (hsurj h)
  let TH : Transversal SH idx :=
    { rep := fun i => f.toFun (TG.rep i)
      idx := fun h => TG.idx (sec h)
      sub := fun h => f.toFun (TG.sub (sec h))
      sub_mem := fun h => ⟨TG.sub (sec h), TG.sub_mem _, rfl⟩
      decomp := fun h => by
        rw [← f.map_mul, ← TG.decomp (sec h), hsec h]
      unique := fun i h ⟨a, ha, hfa⟩ => by
        have hfeq : f.toFun (sec (grpH.mul (f.toFun (TG.rep i)) h)) =
            f.toFun (grpG.mul (TG.rep i) a) := by
          rw [hsec, f.map_mul, hfa]
        have hf := hfiber _ _ hfeq
        have hu := TG.unique i a ha
        refine ⟨by rw [hf.1, hu.1], ?_⟩
        -- f(TG.sub (sec (f(rep i) * h))) = h because rep i * sub = sec(...)
        apply grp_mul_left_cancel grpH (a := f.toFun (TG.rep i))
        have hi_eq : TG.idx (sec (grpH.mul (f.toFun (TG.rep i)) h)) = i := by rw [hf.1, hu.1]
        have hdec := TG.decomp (sec (grpH.mul (f.toFun (TG.rep i)) h))
        rw [hi_eq] at hdec
        have h1 := congrArg f.toFun hdec
        rw [hsec, f.map_mul] at h1
        exact h1.symm }
  have hχ_well : ∀ a b : G, SG.mem a → SG.mem b → f.toFun a = f.toFun b → χG.val a = χG.val b := by
    intro a b ha hb hfab
    let k := grpG.mul a (grpG.inv b)
    have hk : f.toFun k = grpH.one := by
      dsimp only [k]; rw [f.map_mul, grpHom_inv, hfab, grpH.mul_right_inv]
    have hks := hker_sub k hk
    have ha_eq : a = grpG.mul k b := by
      dsimp only [k]; rw [grpG.mul_assoc, grpG.mul_left_inv, grpG.mul_one]
    rw [ha_eq, χG.val_mul k b hks.1 hb, hks.2, one_mul]
  let _ : DecidablePred SH.mem := Classical.decPred SH.mem
  let χH : LinearChar K SH :=
    { val := fun h => if hs : SH.mem h then χG.val (Classical.choose hs) else 1
      val_one := by
        rw [dif_pos SH.one_mem]
        have hsp := Classical.choose_spec SH.one_mem
        rw [hχ_well _ grpG.one hsp.1 SG.one_mem (hsp.2.trans f.map_one.symm), χG.val_one]
      val_mul := fun a b ha hb => by
        rw [dif_pos (SH.mul_mem a b ha hb), dif_pos ha, dif_pos hb]
        have hsp := Classical.choose_spec (SH.mul_mem a b ha hb)
        have hspa := Classical.choose_spec ha
        have hspb := Classical.choose_spec hb
        rw [hχ_well _ (grpG.mul (Classical.choose ha) (Classical.choose hb))
          hsp.1 (SG.mul_mem _ _ hspa.1 hspb.1) (by rw [hsp.2, f.map_mul, hspa.2, hspb.2]),
          χG.val_mul _ _ hspa.1 hspb.1] }
  let ρ_indH := indRep SH TH χH
  have hmat_eq : ∀ g : G, ρ_indH.mat (f.toFun g) = ρ_ind.mat g := by
    intro g
    rw [hρ_ind g]
    funext i j
    dsimp only [ρ_indH, indRep, indMat, TH]
    have hfeq : f.toFun (sec (grpH.mul (f.toFun g) (f.toFun (TG.rep j)))) =
        f.toFun (grpG.mul g (TG.rep j)) := by
      rw [hsec, f.map_mul]
    have hf := hfiber _ _ hfeq
    rw [hf.1]
    by_cases hij : TG.idx (grpG.mul g (TG.rep j)) = i
    · rw [if_pos hij, if_pos hij]
      dsimp only [χH]
      have hmem : SH.mem (f.toFun (TG.sub (sec (grpH.mul (f.toFun g) (f.toFun (TG.rep j)))))) :=
        ⟨_, TG.sub_mem _, rfl⟩
      rw [dif_pos hmem]
      have hsp := Classical.choose_spec hmem
      rw [hχ_well _ _ hsp.1 (TG.sub_mem _) hsp.2, hf.2]
    · rw [if_neg hij, if_neg hij]
  refine ⟨SH, idx, TH, χH, ρ_indH, fun _ => rfl, ⟨?_⟩⟩
  refine
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add := e.map_add
      map_smul := e.map_smul
      intertwine := fun h v => by
        rcases hsurj h with ⟨g, rfl⟩
        rw [hmat_eq g]
        exact e.intertwine g v }

private theorem list_nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp h with ⟨ha, has⟩
    simp only [List.filter_cons]
    cases p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih has⟩

private theorem list_nodup_map_of_inj {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp h with ⟨ha, has⟩
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact ha (hf hfb ▸ hb)

-- Helper: Pigeonhole principle on Fin (m + 1) → Fin m
private theorem pigeonhole_fin {m : Nat} (f : Fin (m + 1) → Fin m) :
    ∃ (i j : Fin (m + 1)), i.1 < j.1 ∧ f i = f j := by
  induction m with
  | zero => exact Fin.elim0 (f ⟨0, by decide⟩)
  | succ m ih =>
    by_cases hex : ∃ i : Fin (m + 1), f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    · rcases hex with ⟨i, hi⟩
      exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨m + 1, Nat.lt_succ_self (m + 1)⟩, i.2, hi⟩
    · -- All f i (i ≤ m) avoid v := f (m + 1), so compress Fin (m + 1) \ {v} into Fin m
      let v := f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      let compress : Fin (m + 1) → Fin m := fun i =>
        let y := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        if h : y.1 < v.1 then ⟨y.1, by have := v.2; omega⟩
        else ⟨y.1 - 1, by
          have hne : y ≠ v := fun heq => hex ⟨i, heq⟩
          have hne_val : y.1 ≠ v.1 := fun hv => hne (Fin.ext hv)
          have := y.2
          omega⟩
      rcases ih compress with ⟨i, j, hij, hceq⟩
      refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩, hij, ?_⟩
      apply Fin.ext
      have hv_eq := congrArg Fin.val hceq
      dsimp only [compress] at hv_eq
      have hnei : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ v.1 := fun h => hex ⟨i, Fin.ext h⟩
      have hnej : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 ≠ v.1 := fun h => hex ⟨j, Fin.ext h⟩
      by_cases hi : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 < v.1 <;>
      by_cases hj : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 < v.1
      · rw [dif_pos hi, dif_pos hj] at hv_eq; exact hv_eq
      · rw [dif_pos hi, dif_neg hj] at hv_eq; dsimp only at hv_eq; omega
      · rw [dif_neg hi, dif_pos hj] at hv_eq; dsimp only at hv_eq; omega
      · rw [dif_neg hi, dif_neg hj] at hv_eq; dsimp only at hv_eq; omega

-- Helper: Injective function Fin m → Fin m is surjective
private theorem fin_inj_surj {m : Nat} (f : Fin m → Fin m) (hinj : Function.Injective f) :
    Function.Surjective f := by
  intro y
  by_contra hno
  let g : Fin (m + 1) → Fin m := fun i =>
    if h : i.1 < m then f ⟨i.1, h⟩ else y
  rcases pigeonhole_fin g with ⟨i, j, hij, heq⟩
  have hj_le : j.1 ≤ m := Nat.le_of_lt_succ j.2
  have hi_lt : i.1 < m := by omega
  dsimp only [g] at heq
  rw [dif_pos hi_lt] at heq
  by_cases hj_lt : j.1 < m
  · rw [dif_pos hj_lt] at heq
    have := congrArg Fin.val (hinj heq)
    dsimp only at this
    omega
  · rw [dif_neg hj_lt] at heq
    exact hno ⟨⟨i.1, hi_lt⟩, heq⟩

-- Helper: Quotient group structure on Fin m from a normal subgroup A with transversal T
private def quotGrpOfNormal {G : Type} {n m : Nat} (grpG : FinGrp G n)
    (A : Subgroup grpG) (hnorm : IsNormal A) (T : Transversal A m) : FinGrp (Fin m) m where
  one := T.idx grpG.one
  mul i j := T.idx (grpG.mul (T.rep i) (T.rep j))
  inv i := T.idx (grpG.inv (T.rep i))
  mul_assoc i j k := by
    -- T.idx (g₁ * g₂) depends only on cosets of g₁, g₂
    have hcoset : ∀ g₁ g₂ : G, T.idx g₁ = T.idx g₂ ↔ A.mem (grpG.mul (grpG.inv g₁) g₂) := by
      intro g₁ g₂
      constructor
      · intro h
        rw [T.decomp g₁, T.decomp g₂, h, grp_inv_mul, grpG.mul_assoc,
          ← grpG.mul_assoc (grpG.inv (T.rep (T.idx g₂))), grpG.mul_left_inv, grpG.one_mul]
        exact A.mul_mem _ _ (A.inv_mem _ (T.sub_mem g₁)) (T.sub_mem g₂)
      · intro h
        have hg2 : g₂ = grpG.mul (T.rep (T.idx g₁)) (grpG.mul (T.sub g₁) (grpG.mul (grpG.inv g₁) g₂)) := by
          calc g₂ = grpG.mul g₁ (grpG.mul (grpG.inv g₁) g₂) := by
                rw [← grpG.mul_assoc, grpG.mul_right_inv, grpG.one_mul]
            _ = grpG.mul (grpG.mul (T.rep (T.idx g₁)) (T.sub g₁)) (grpG.mul (grpG.inv g₁) g₂) := by
                rw [← T.decomp g₁]
            _ = grpG.mul (T.rep (T.idx g₁)) (grpG.mul (T.sub g₁) (grpG.mul (grpG.inv g₁) g₂)) :=
                grpG.mul_assoc _ _ _
        conv_rhs => rw [hg2]
        exact (T.unique (T.idx g₁) _ (A.mul_mem _ _ (T.sub_mem g₁) h)).1.symm
    have hmul_idx : ∀ a b : G,
        T.idx (grpG.mul a b) = T.idx (grpG.mul (T.rep (T.idx a)) (T.rep (T.idx b))) := by
      intro a b
      apply (hcoset _ _).mpr
      have ha : a = grpG.mul (T.rep (T.idx a)) (T.sub a) := T.decomp a
      have hb : b = grpG.mul (T.rep (T.idx b)) (T.sub b) := T.decomp b
      -- (a*b)⁻¹ * (rep(a)*rep(b)) = b⁻¹ * (sub a)⁻¹ * rep(b) = (sub b)⁻¹ * (rep(b)⁻¹ * (sub a)⁻¹ * rep(b)) ∈ A
      have h1 : grpG.mul (grpG.inv (grpG.mul a b)) (grpG.mul (T.rep (T.idx a)) (T.rep (T.idx b))) =
          grpG.mul (grpG.inv (T.sub b))
            (grpG.mul (grpG.mul (grpG.inv (T.rep (T.idx b))) (grpG.inv (T.sub a)))
              (grpG.inv (grpG.inv (T.rep (T.idx b))))) := by
        let ra := T.rep (T.idx a)
        let rb := T.rep (T.idx b)
        let sa := T.sub a
        let sb := T.sub b
        change grpG.mul (grpG.inv (grpG.mul a b)) (grpG.mul ra rb) =
          grpG.mul (grpG.inv sb) (grpG.mul (grpG.mul (grpG.inv rb) (grpG.inv sa)) (grpG.inv (grpG.inv rb)))
        rw [grp_inv_inv, ha, hb]
        change grpG.mul (grpG.inv (grpG.mul (grpG.mul ra sa) (grpG.mul rb sb))) (grpG.mul ra rb) =
          grpG.mul (grpG.inv sb) (grpG.mul (grpG.mul (grpG.inv rb) (grpG.inv sa)) rb)
        rw [grp_inv_mul, grp_inv_mul, grp_inv_mul]
        simp only [grpG.mul_assoc]
        congr 1; congr 1; congr 1
        rw [← grpG.mul_assoc (grpG.inv ra), grpG.mul_left_inv, grpG.one_mul]
      rw [h1]
      exact A.mul_mem _ _ (A.inv_mem _ (T.sub_mem b))
        (hnorm (grpG.inv (T.rep (T.idx b))) (grpG.inv (T.sub a)) (A.inv_mem _ (T.sub_mem a)))
    have hrep_idx : ∀ x : Fin m, T.idx (T.rep x) = x := fun x => by
      have h := (T.unique x grpG.one A.one_mem).1
      rw [grpG.mul_one] at h; exact h
    change T.idx (grpG.mul (T.rep (T.idx (grpG.mul (T.rep i) (T.rep j)))) (T.rep k)) =
      T.idx (grpG.mul (T.rep i) (T.rep (T.idx (grpG.mul (T.rep j) (T.rep k)))))
    calc T.idx (grpG.mul (T.rep (T.idx (grpG.mul (T.rep i) (T.rep j)))) (T.rep k))
        = T.idx (grpG.mul (T.rep (T.idx (grpG.mul (T.rep i) (T.rep j)))) (T.rep (T.idx (T.rep k)))) := by
            rw [hrep_idx k]
      _ = T.idx (grpG.mul (grpG.mul (T.rep i) (T.rep j)) (T.rep k)) := (hmul_idx _ _).symm
      _ = T.idx (grpG.mul (T.rep i) (grpG.mul (T.rep j) (T.rep k))) := by rw [grpG.mul_assoc]
      _ = T.idx (grpG.mul (T.rep (T.idx (T.rep i))) (T.rep (T.idx (grpG.mul (T.rep j) (T.rep k))))) :=
            hmul_idx _ _
      _ = T.idx (grpG.mul (T.rep i) (T.rep (T.idx (grpG.mul (T.rep j) (T.rep k))))) := by
            rw [hrep_idx i]
  one_mul i := by
    have h1 := T.decomp grpG.one
    have hrep1 : T.rep (T.idx grpG.one) = grpG.inv (T.sub grpG.one) := by
      apply grp_mul_right_cancel grpG (c := T.sub grpG.one)
      rw [grpG.mul_left_inv]; exact h1.symm
    have h2 : grpG.mul (T.rep (T.idx grpG.one)) (T.rep i) =
        grpG.mul (T.rep i) (grpG.mul (grpG.mul (grpG.inv (T.rep i)) (grpG.inv (T.sub grpG.one)))
          (grpG.inv (grpG.inv (T.rep i)))) := by
      rw [grp_inv_inv, hrep1]
      simp only [grpG.mul_assoc]
      rw [← grpG.mul_assoc (T.rep i) (grpG.inv (T.rep i)), grpG.mul_right_inv, grpG.one_mul]
    rw [h2]
    exact (T.unique i _ (hnorm _ _ (A.inv_mem _ (T.sub_mem grpG.one)))).1
  mul_one i := by
    have h1 := T.decomp grpG.one
    have hrep1 : T.rep (T.idx grpG.one) = grpG.inv (T.sub grpG.one) := by
      apply grp_mul_right_cancel grpG (c := T.sub grpG.one)
      rw [grpG.mul_left_inv]; exact h1.symm
    rw [hrep1]
    exact (T.unique i _ (A.inv_mem _ (T.sub_mem grpG.one))).1
  mul_left_inv i := by
    have hdec := T.decomp (grpG.inv (T.rep i))
    have h1 : grpG.mul (T.rep (T.idx (grpG.inv (T.rep i)))) (T.rep i) =
        grpG.mul (grpG.mul (grpG.inv (T.rep i)) (grpG.inv (T.sub (grpG.inv (T.rep i))))) (T.rep i) := by
      congr 1
      apply grp_mul_right_cancel grpG (c := T.sub (grpG.inv (T.rep i)))
      rw [grpG.mul_assoc, grpG.mul_left_inv, grpG.mul_one]
      exact hdec.symm
    have hmem : A.mem (grpG.mul (T.rep (T.idx (grpG.inv (T.rep i)))) (T.rep i)) := by
      rw [h1]
      have h2 := hnorm (grpG.inv (T.rep i)) (grpG.inv (T.sub (grpG.inv (T.rep i))))
        (A.inv_mem _ (T.sub_mem _))
      rw [grp_inv_inv] at h2
      exact h2
    have hdec1 := T.decomp grpG.one
    have heq : grpG.mul (T.rep (T.idx (grpG.inv (T.rep i)))) (T.rep i) =
        grpG.mul (T.rep (T.idx grpG.one)) (grpG.mul (T.sub grpG.one)
          (grpG.mul (T.rep (T.idx (grpG.inv (T.rep i)))) (T.rep i))) := by
      rw [← grpG.mul_assoc, ← hdec1, grpG.one_mul]
    rw [heq]
    exact (T.unique (T.idx grpG.one) _ (A.mul_mem _ _ (T.sub_mem grpG.one) hmem)).1
  mul_right_inv i := by
    have hdec := T.decomp (grpG.inv (T.rep i))
    have h1 : grpG.mul (T.rep i) (T.rep (T.idx (grpG.inv (T.rep i)))) =
        grpG.inv (T.sub (grpG.inv (T.rep i))) := by
      apply grp_mul_right_cancel grpG (c := T.sub (grpG.inv (T.rep i)))
      rw [grpG.mul_assoc, ← hdec, grpG.mul_right_inv, grpG.mul_left_inv]
    have hmem : A.mem (grpG.mul (T.rep i) (T.rep (T.idx (grpG.inv (T.rep i))))) := by
      rw [h1]; exact A.inv_mem _ (T.sub_mem _)
    have hdec1 := T.decomp grpG.one
    have heq : grpG.mul (T.rep i) (T.rep (T.idx (grpG.inv (T.rep i)))) =
        grpG.mul (T.rep (T.idx grpG.one)) (grpG.mul (T.sub grpG.one)
          (grpG.mul (T.rep i) (T.rep (T.idx (grpG.inv (T.rep i)))))) := by
      rw [← grpG.mul_assoc, ← hdec1, grpG.one_mul]
    rw [heq]
    exact (T.unique (T.idx grpG.one) _ (A.mul_mem _ _ (T.sub_mem grpG.one) hmem)).1
  toFin i := i
  ofFin i := i
  toFin_ofFin _ := rfl
  ofFin_toFin _ := rfl

-- Helper: In a finite group of prime order p, every non-identity element has order p
private theorem prime_grp_order {Q : Type} {p : Nat} (grpQ : FinGrp Q p)
    (hp : IsPrimeNat p) (x : Q) (hx : x ≠ grpQ.one) :
    grpPow grpQ x p = grpQ.one ∧
    (∀ k : Nat, 1 ≤ k → k < p → grpPow grpQ x k ≠ grpQ.one) := by
  -- Find minimal r ≥ 1 with x^r = 1 via pigeonhole on Fin (p + 1) → Fin p
  have hex_pos : ∃ r : Nat, 1 ≤ r ∧ r ≤ p ∧ grpPow grpQ x r = grpQ.one := by
    let f : Fin (p + 1) → Fin p := fun i => grpQ.toFin (grpPow grpQ x i.1)
    rcases pigeonhole_fin f with ⟨i, j, hij, heq⟩
    have hpow_eq : grpPow grpQ x i.1 = grpPow grpQ x j.1 := by
      have h1 := congrArg grpQ.ofFin heq
      dsimp only [f] at h1
      rw [grpQ.ofFin_toFin, grpQ.ofFin_toFin] at h1
      exact h1
    refine ⟨j.1 - i.1, by omega, by have := j.2; omega, ?_⟩
    have hj_eq : j.1 = i.1 + (j.1 - i.1) := by omega
    rw [hj_eq, grpPow_add] at hpow_eq
    apply grp_mul_left_cancel grpQ (a := grpPow grpQ x i.1)
    rw [grpQ.mul_one]
    exact hpow_eq.symm
  -- Find minimal r ≥ 1 with x^r = 1
  have hmin : ∃ r : Nat, 1 ≤ r ∧ r ≤ p ∧ grpPow grpQ x r = grpQ.one ∧
      ∀ k : Nat, 1 ≤ k → k < r → grpPow grpQ x k ≠ grpQ.one := by
    have hstep : ∀ (b : Nat), (∃ r, 1 ≤ r ∧ r ≤ b ∧ grpPow grpQ x r = grpQ.one) →
        ∃ r, 1 ≤ r ∧ r ≤ b ∧ grpPow grpQ x r = grpQ.one ∧
          ∀ k, 1 ≤ k → k < r → grpPow grpQ x k ≠ grpQ.one := by
      intro b
      induction b with
      | zero => rintro ⟨r, hr1, hr0, _⟩; omega
      | succ b ih =>
        intro hex
        by_cases hex_b : ∃ r, 1 ≤ r ∧ r ≤ b ∧ grpPow grpQ x r = grpQ.one
        · rcases ih hex_b with ⟨r, hr1, hrb, hrp, hrmin⟩
          exact ⟨r, hr1, Nat.le_succ_of_le hrb, hrp, hrmin⟩
        · rcases hex with ⟨r, hr1, hrb1, hrp⟩
          have hreq : r = b + 1 := by
            by_contra hne
            exact hex_b ⟨r, hr1, by omega, hrp⟩
          subst hreq
          refine ⟨b + 1, hr1, Nat.le_refl _, hrp, fun k hk1 hkl hkp => hex_b ⟨k, hk1, by omega, hkp⟩⟩
    exact hstep p hex_pos
  rcases hmin with ⟨r, hr1, hrp, hxr, hmin_r⟩
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr_eq : r = 1 := by omega
    subst hr_eq
    dsimp only [grpPow] at hxr
    rw [grpQ.mul_one] at hxr
    exact hx hxr
  -- Show r ∣ p via left cosets of ⟨x⟩ (size r) in Q (size p)
  have hdiv : r ∣ p := by
    -- ⟨x⟩ = {x^k | k < r} has size r; left cosets partition Q of size p
    -- Define equivalence relation a ~ b ↔ ∃ k < r, b = a * x^k; each coset has exact size r
    have hpow_inj : ∀ a b : Fin r, grpPow grpQ x a.1 = grpPow grpQ x b.1 → a = b := by
      intro a b hab
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hb : b.1 = a.1 + (b.1 - a.1) := by omega
        rw [hb, grpPow_add] at hab
        have h1 : grpPow grpQ x (b.1 - a.1) = grpQ.one := by
          apply grp_mul_left_cancel grpQ (a := grpPow grpQ x a.1)
          rw [grpQ.mul_one]; exact hab.symm
        exact hmin_r (b.1 - a.1) (by omega) (by have := b.2; omega) h1
      · have ha : a.1 = b.1 + (a.1 - b.1) := by omega
        rw [ha, grpPow_add] at hab
        have h1 : grpPow grpQ x (a.1 - b.1) = grpQ.one := by
          apply grp_mul_left_cancel grpQ (a := grpPow grpQ x b.1)
          rw [grpQ.mul_one]; exact hab
        exact hmin_r (a.1 - b.1) (by omega) (by have := a.2; omega) h1
    -- Count by induction on remaining uncovered elements of Fin p
    have hcount : ∀ (S : List (Fin p)), S.Nodup →
        (∀ i ∈ S, ∀ k : Fin r, grpQ.toFin (grpQ.mul (grpQ.ofFin i) (grpPow grpQ x k.1)) ∈ S) →
        r ∣ S.length := by
      intro S
      have hgen : ∀ (bound : Nat) (S : List (Fin p)), S.length ≤ bound → S.Nodup →
          (∀ i ∈ S, ∀ k : Fin r, grpQ.toFin (grpQ.mul (grpQ.ofFin i) (grpPow grpQ x k.1)) ∈ S) →
          r ∣ S.length := by
        intro bound
        induction bound with
        | zero =>
          intro S hlen _ _
          have h0 : S.length = 0 := by omega
          rw [h0]; exact Nat.dvd_zero r
        | succ bound ih =>
          intro S hlen hnd hclosed
          cases S with
          | nil => exact Nat.dvd_zero r
          | cons i0 rest =>
            let coset : List (Fin p) := (List.finRange r).map fun k =>
              grpQ.toFin (grpQ.mul (grpQ.ofFin i0) (grpPow grpQ x k.1))
            have hcoset_len : coset.length = r := by
              dsimp only [coset]; rw [List.length_map, List.length_finRange]
            have hcoset_nd : coset.Nodup := by
              dsimp only [coset]
              apply list_nodup_map_of_inj _ (List.nodup_finRange r)
              intro a b hab
              have h1 := congrArg grpQ.ofFin hab
              rw [grpQ.ofFin_toFin, grpQ.ofFin_toFin] at h1
              exact hpow_inj a b (grp_mul_left_cancel grpQ h1)
            have hcoset_sub : ∀ z ∈ coset, z ∈ (i0 :: rest) := by
              intro z hz
              rcases List.mem_map.mp hz with ⟨k, _, rfl⟩
              exact hclosed i0 List.mem_cons_self k
            let S' := (i0 :: rest).filter (fun z => !coset.contains z)
            have hS'_nd : S'.Nodup := list_nodup_filter _ hnd
            have hS'_closed : ∀ i ∈ S', ∀ k : Fin r,
                grpQ.toFin (grpQ.mul (grpQ.ofFin i) (grpPow grpQ x k.1)) ∈ S' := by
              intro i hi k
              rcases List.mem_filter.mp hi with ⟨hi_mem, hi_not⟩
              refine List.mem_filter.mpr ⟨hclosed i hi_mem k, ?_⟩
              rw [Bool.not_eq_true'] at hi_not ⊢
              rw [Bool.eq_false_iff] at hi_not ⊢
              intro hcont
              have hmem_c : grpQ.toFin (grpQ.mul (grpQ.ofFin i) (grpPow grpQ x k.1)) ∈ coset :=
                List.contains_iff_mem.mp hcont
              rcases List.mem_map.mp hmem_c with ⟨j, _, hj⟩
              have h1 := congrArg grpQ.ofFin hj
              rw [grpQ.ofFin_toFin, grpQ.ofFin_toFin] at h1
              -- i = i0 * x^(j - k mod r) ∈ coset!
              let m_idx : Fin r := ⟨(j.1 + (r - k.1)) % r, Nat.mod_lt _ (by omega)⟩
              have hpow_mod : ∀ a : Nat, grpPow grpQ x (a % r) = grpPow grpQ x a := by
                intro a
                have hdiv_eq : a = r * (a / r) + a % r := (Nat.div_add_mod a r).symm
                have hpr : ∀ t : Nat, grpPow grpQ x (r * t) = grpQ.one := by
                  intro t; induction t with
                  | zero => rfl
                  | succ t iht => rw [Nat.mul_succ, grpPow_add, iht, grpQ.one_mul, hxr]
                conv_rhs => rw [hdiv_eq, grpPow_add, hpr (a / r), grpQ.one_mul]
              have hi_eq : grpQ.ofFin i = grpQ.mul (grpQ.ofFin i0) (grpPow grpQ x m_idx.1) := by
                apply grp_mul_right_cancel grpQ (c := grpPow grpQ x k.1)
                rw [← h1, grpQ.mul_assoc, ← grpPow_add]
                dsimp only [m_idx]
                have hmod_eq : grpPow grpQ x ((j.1 + (r - k.1)) % r + k.1) = grpPow grpQ x j.1 := by
                  rw [← hpow_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt k.2),
                    Nat.add_mod_right, hpow_mod]
                rw [hmod_eq]
              have hi_in : i ∈ coset := by
                have hto := congrArg grpQ.toFin hi_eq
                rw [grpQ.toFin_ofFin] at hto
                rw [hto]
                exact List.mem_map.mpr ⟨m_idx, List.mem_finRange m_idx, rfl⟩
              exact hi_not (List.contains_iff_mem.mpr hi_in)
            -- Length of (i0 :: rest) = coset.length + S'.length
            have hpart_len : (i0 :: rest).length = coset.length + S'.length := by
              have hsplit : ∀ (L : List (Fin p)),
                  L.length = (L.filter (fun z => coset.contains z)).length +
                    (L.filter (fun z => !coset.contains z)).length := by
                intro L
                induction L with
                | nil => rfl
                | cons a as iha =>
                  simp only [List.length_cons, List.filter_cons]
                  cases hca : coset.contains a
                  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              have hfilt_eq : ((i0 :: rest).filter (fun z => coset.contains z)).length = coset.length := by
                have hsub1 : ∀ z ∈ (i0 :: rest).filter (fun z => coset.contains z), z ∈ coset :=
                  fun z hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2
                have hsub2 : ∀ z ∈ coset, z ∈ (i0 :: rest).filter (fun z => coset.contains z) :=
                  fun z hz => List.mem_filter.mpr ⟨hcoset_sub z hz, List.contains_iff_mem.mpr hz⟩
                have hle_nd : ∀ (A B : List (Fin p)), A.Nodup → (∀ z ∈ A, z ∈ B) → A.length ≤ B.length := by
                  intro A
                  induction A with
                  | nil => intro _ _ _; exact Nat.zero_le _
                  | cons a as iha =>
                    intro B hndA hsub
                    rcases List.nodup_cons.mp hndA with ⟨ha_not, hnd_as⟩
                    have ha_in : a ∈ B := hsub a List.mem_cons_self
                    let B' := B.erase a
                    have hsub' : ∀ z ∈ as, z ∈ B' := by
                      intro z hz
                      have hne : z ≠ a := fun h => ha_not (h ▸ hz)
                      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem a hz))
                    have hle' := iha B' hnd_as hsub'
                    have hlen_er : B'.length + 1 = B.length := by
                      dsimp only [B']
                      rw [List.length_erase_of_mem ha_in]
                      have hpos : 0 < B.length := List.length_pos_of_mem ha_in
                      omega
                    simp only [List.length_cons]
                    omega
                exact Nat.le_antisymm
                  (hle_nd _ _ (list_nodup_filter _ hnd) hsub1)
                  (hle_nd _ _ hcoset_nd hsub2)
              rw [hsplit (i0 :: rest), hfilt_eq]
            have hS'_le : S'.length ≤ bound := by omega
            have hdvd' := ih S' hS'_le hS'_nd hS'_closed
            rw [hpart_len, hcoset_len]
            exact Nat.dvd_add (Nat.dvd_refl r) hdvd'
      exact hgen S.length S (Nat.le_refl _)
    have hfull := hcount (List.finRange p) (List.nodup_finRange p)
      (fun _ _ _ => List.mem_finRange _)
    rw [List.length_finRange] at hfull
    exact hfull
  have hr_eq_p : r = p := by
    rcases hp.2 r hdiv with h1 | hp_eq
    · omega
    · exact hp_eq
  subst hr_eq_p
  exact ⟨hxr, hmin_r⟩

-- Pillar 1(d): Abelian normal subgroup of prime index p implies M-group
private theorem part1_abelian_prime_index {K G : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n p : Nat} (grpG : FinGrp G n) (A : Subgroup grpG)
    (hp : IsPrimeNat p) (hnorm : IsNormal A)
    (hab : ∀ a b : G, A.mem a → A.mem b → grpG.mul a b = grpG.mul b a)
    (hT : Nonempty (Transversal A p)) : IsMGroup K grpG := by
  rcases hT with ⟨T⟩
  -- Pick x ∈ G \ A
  have hex_x : ∃ x : G, ¬ A.mem x := by
    by_contra hno
    have hallA : ∀ g : G, A.mem g := fun g => Classical.byContradiction (fun hna => hno ⟨g, hna⟩)
    let i0 : Fin p := ⟨0, Nat.lt_of_lt_of_le (by decide) hp.1⟩
    let i1 : Fin p := ⟨1, Nat.lt_of_lt_of_le (by decide) hp.1⟩
    have h1 := T.unique i1 (grpG.mul (grpG.inv (T.rep i1)) (T.rep i0))
      (A.mul_mem _ _ (A.inv_mem _ (hallA _)) (hallA _))
    rw [← grpG.mul_assoc, grpG.mul_right_inv, grpG.one_mul] at h1
    have h0' := T.unique i0 grpG.one A.one_mem
    rw [grpG.mul_one] at h0'
    have heq : i1 = i0 := by rw [← h1.1, h0'.1]
    exact Nat.one_ne_zero (congrArg Fin.val heq)
  rcases hex_x with ⟨x, hx_not⟩
  -- Build quotient group Q = G/A of prime order p
  let grpQ := quotGrpOfNormal grpG A hnorm T
  have hq_hom : ∀ a b : G, T.idx (grpG.mul a b) = grpQ.mul (T.idx a) (T.idx b) := by
    intro a b
    dsimp only [grpQ, quotGrpOfNormal]
    have ha := T.decomp a
    have hb := T.decomp b
    have hmul : grpG.mul a b =
        grpG.mul (grpG.mul (T.rep (T.idx a)) (T.rep (T.idx b)))
          (grpG.mul (grpG.mul (grpG.mul (grpG.inv (T.rep (T.idx b))) (T.sub a))
            (grpG.inv (grpG.inv (T.rep (T.idx b))))) (T.sub b)) := by
      rw [grp_inv_inv]
      conv_lhs => rw [ha, hb]
      simp only [grpG.mul_assoc]
      congr 1
      rw [← grpG.mul_assoc (T.rep (T.idx b)) (grpG.inv (T.rep (T.idx b))),
        grpG.mul_right_inv, grpG.one_mul]
    conv_lhs => rw [hmul, T.decomp (grpG.mul (T.rep (T.idx a)) (T.rep (T.idx b))), grpG.mul_assoc]
    exact (T.unique _ _ (A.mul_mem _ _ (T.sub_mem _)
      (A.mul_mem _ _ (hnorm _ _ (T.sub_mem a)) (T.sub_mem b)))).1
  have hq_pow : ∀ k : Nat, T.idx (grpPow grpG x k) = grpPow grpQ (T.idx x) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [grpPow]; rw [hq_hom, ih]
  have hmem_iff : ∀ g : G, A.mem g ↔ T.idx g = grpQ.one := by
    intro g
    constructor
    · intro hg
      have h1 := T.decomp grpG.one
      have h2 : g = grpG.mul (T.rep (T.idx grpG.one)) (grpG.mul (T.sub grpG.one) g) := by
        rw [← grpG.mul_assoc, ← h1, grpG.one_mul]
      rw [h2]
      exact (T.unique (T.idx grpG.one) _ (A.mul_mem _ _ (T.sub_mem grpG.one) hg)).1
    · intro hidx
      have h1 := T.decomp g
      have h2 := T.decomp grpG.one
      have hrep1 : T.rep (T.idx grpG.one) = grpG.inv (T.sub grpG.one) := by
        apply grp_mul_right_cancel grpG (c := T.sub grpG.one)
        rw [grpG.mul_left_inv]; exact h2.symm
      rw [hidx] at h1
      dsimp only [grpQ, quotGrpOfNormal] at h1
      rw [hrep1] at h1
      rw [h1]
      exact A.mul_mem _ _ (A.inv_mem _ (T.sub_mem grpG.one)) (T.sub_mem g)
  have hqx_ne : T.idx x ≠ grpQ.one := fun h => hx_not ((hmem_iff x).mpr h)
  have hord := prime_grp_order grpQ hp (T.idx x) hqx_ne
  have hxp_mem : A.mem (grpPow grpG x p) := (hmem_iff _).mpr (by rw [hq_pow, hord.1])
  -- Powers x^0, ..., x^(p-1) give a cyclic transversal Tx of A in G
  have hpow_inj : Function.Injective (fun k : Fin p => T.idx (grpPow grpG x k.1)) := by
    intro a b hab
    apply Fin.ext
    by_contra hne
    dsimp only at hab
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [hq_pow, hq_pow] at hab
      have hb : b.1 = a.1 + (b.1 - a.1) := by omega
      rw [hb, grpPow_add] at hab
      have h1 : grpPow grpQ (T.idx x) (b.1 - a.1) = grpQ.one := by
        apply grp_mul_left_cancel grpQ (a := grpPow grpQ (T.idx x) a.1)
        rw [grpQ.mul_one]; exact hab.symm
      exact hord.2 (b.1 - a.1) (by omega) (by have := b.2; omega) h1
    · rw [hq_pow, hq_pow] at hab
      have ha : a.1 = b.1 + (a.1 - b.1) := by omega
      rw [ha, grpPow_add] at hab
      have h1 : grpPow grpQ (T.idx x) (a.1 - b.1) = grpQ.one := by
        apply grp_mul_left_cancel grpQ (a := grpPow grpQ (T.idx x) b.1)
        rw [grpQ.mul_one]; exact hab
      exact hord.2 (a.1 - b.1) (by omega) (by have := a.2; omega) h1
  have hpow_surj := fin_inj_surj _ hpow_inj
  let idxX : G → Fin p := fun g => Classical.choose (hpow_surj (T.idx g))
  have hidxX : ∀ g : G, T.idx (grpPow grpG x (idxX g).1) = T.idx g :=
    fun g => Classical.choose_spec (hpow_surj (T.idx g))
  let Tx : Transversal A p :=
    { rep := fun k => grpPow grpG x k.1
      idx := idxX
      sub := fun g => grpG.mul (grpG.inv (grpPow grpG x (idxX g).1)) g
      sub_mem := fun g => by
        apply (hmem_iff _).mpr
        rw [hq_hom]
        have hinv_idx : T.idx (grpG.inv (grpPow grpG x (idxX g).1)) =
            grpQ.inv (T.idx (grpPow grpG x (idxX g).1)) := by
          apply grp_mul_right_cancel grpQ (c := T.idx (grpPow grpG x (idxX g).1))
          rw [← hq_hom, grpG.mul_left_inv, grpQ.mul_left_inv]; rfl
        rw [hinv_idx, hidxX g, grpQ.mul_left_inv]
      decomp := fun g => by rw [← grpG.mul_assoc, grpG.mul_right_inv, grpG.one_mul]
      unique := fun i h hh => by
        have hidx_eq : idxX (grpG.mul (grpPow grpG x i.1) h) = i := by
          apply hpow_inj
          dsimp only
          rw [hidxX, hq_hom, (hmem_iff h).mp hh, grpQ.mul_one]
        refine ⟨hidx_eq, ?_⟩
        rw [hidx_eq, ← grpG.mul_assoc, grpG.mul_left_inv, grpG.one_mul] }
  -- Now prove every irreducible ρ of grpG is monomial!
  intro d ρ hirr
  -- Find a minimal nonzero A-invariant subspace W ⊆ K^d (using strong induction on dim)
  let IsAInv (W : VecSubspace K d) : Prop :=
    ∀ a : G, A.mem a → ∀ v : Vec K d, W.mem v → W.mem (matVec (ρ.mat a) v)
  have hex_eigA : ∃ (v₀ : Vec K d) (χ : LinearChar K A),
      v₀ ≠ vecZero ∧ ∀ a : G, A.mem a → matVec (ρ.mat a) v₀ = vecScale (χ.val a) v₀ := by
    -- Find a minimal nonzero A-invariant subspace W
    have hminW : ∀ (bound : Nat),
        (∃ W : VecSubspace K d, IsAInv W ∧ ∃ (m : Nat) (vs : Fin m → Vec K d),
          1 ≤ m ∧ m ≤ bound ∧ LinIndep vs ∧ ∀ v, W.mem v ↔ inSpan vs v) →
        ∃ (W : VecSubspace K d) (m : Nat) (vs : Fin m → Vec K d),
          IsAInv W ∧ 1 ≤ m ∧ LinIndep vs ∧ (∀ v, W.mem v ↔ inSpan vs v) ∧
          (∀ U : VecSubspace K d, IsAInv U → (∀ v, U.mem v → W.mem v) →
            (∀ v, U.mem v → v = vecZero) ∨ (∀ v, W.mem v → U.mem v)) := by
      intro bound
      induction bound with
      | zero => rintro ⟨_, _, m, _, hm1, hm0, _⟩; omega
      | succ bound ih =>
        rintro ⟨W, hW, m, vs, hm1, hmb, hind, hspan⟩
        by_cases hmin : ∀ U : VecSubspace K d, IsAInv U → (∀ v, U.mem v → W.mem v) →
            (∀ v, U.mem v → v = vecZero) ∨ (∀ v, W.mem v → U.mem v)
        · exact ⟨W, m, vs, hW, hm1, hind, hspan, hmin⟩
        · have hexU : ∃ U : VecSubspace K d, IsAInv U ∧ (∀ v, U.mem v → W.mem v) ∧
              (∃ v, U.mem v ∧ v ≠ vecZero) ∧ (∃ v, W.mem v ∧ ¬ U.mem v) := by
            by_contra hno; apply hmin; intro U hU hUW
            by_cases h0 : ∀ v, U.mem v → v = vecZero
            · exact Or.inl h0
            · right; by_contra hna
              have h1 : ∃ v, U.mem v ∧ v ≠ vecZero := by
                by_contra h1'; apply h0; intro v hv; exact Classical.byContradiction (fun hne => h1' ⟨v, hv, hne⟩)
              have h2 : ∃ v, W.mem v ∧ ¬ U.mem v := by
                by_contra h2'; apply hna; intro v hv; exact Classical.byContradiction (fun hnu => h2' ⟨v, hv, hnu⟩)
              exact hno ⟨U, hU, hUW, h1, h2⟩
          rcases hexU with ⟨U, hU, hUW, ⟨u0, hu0, hu0_ne⟩, ⟨w1, hw1, hw1_not⟩⟩
          rcases exists_basis U with ⟨k, us, _, hindU, hspanU⟩
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hke : k = 0 := by omega
            subst hke
            rcases (hspanU u0).mp hu0 with ⟨cs, hcs⟩
            have h0 : linComb cs us = vecZero := by funext i; rfl
            rw [h0] at hcs; exact hu0_ne hcs.symm
          have hk_lt : k < m := by
            have hnot_u : ¬ inSpan us w1 := fun hs => hw1_not ((hspanU w1).mpr hs)
            have hle := steinitz_exchange _ vs (linIndep_snoc us w1 hindU hnot_u) (fun j => by
              by_cases hj : j.1 < k
              · rw [dif_pos hj]
                exact (hspan _).mp (hUW _ ((hspanU _).mpr ⟨stdBasis ⟨j.1, hj⟩, linComb_stdBasis_coeff us _⟩))
              · rw [dif_neg hj]; exact (hspan w1).mp hw1)
            omega
          exact ih ⟨U, hU, k, us, hk1, by omega, hindU, hspanU⟩
    let Wtop : VecSubspace K d :=
      { mem := fun _ => True, zero_mem := trivial, add_mem := fun _ _ _ _ => trivial, smul_mem := fun _ _ _ => trivial }
    have hWtop_span : ∀ v : Vec K d, Wtop.mem v ↔ inSpan (stdBasis (K := K) (d := d)) v :=
      fun v => ⟨fun _ => ⟨v, (vec_eq_linComb_stdBasis v).symm⟩, fun _ => trivial⟩
    rcases hminW d ⟨Wtop, fun _ _ _ _ => trivial, d, stdBasis, hirr.1, Nat.le_refl d, linIndep_stdBasis, hWtop_span⟩
      with ⟨W, m, vs, hW_inv, hm1, hind, hspan, hW_min⟩
    -- For every a ∈ A, ρ(a) restricted to W commutes with all ρ(b) (b ∈ A), hence is scalar on W!
    have hscalA : ∀ a : G, A.mem a → ∃ lam : K, ∀ v : Vec K d, W.mem v → matVec (ρ.mat a) v = vecScale lam v := by
      intro a ha
      -- Matrix of ρ(a) in basis vs
      have hcoord : ∀ j : Fin m, ∃ cs : Fin m → K, linComb cs vs = matVec (ρ.mat a) (vs j) := fun j =>
        (hspan _).mp (hW_inv a ha (vs j) ((hspan _).mpr ⟨stdBasis j, linComb_stdBasis_coeff vs j⟩))
      let Ma : Mat K m := fun i j => Classical.choose (hcoord j) i
      have hMa : ∀ cs : Vec K m, linComb (matVec Ma cs) vs = matVec (ρ.mat a) (linComb cs vs) := by
        intro cs
        rw [matVec_linComb]
        have h1 : linComb cs (fun j => matVec (ρ.mat a) (vs j)) =
            linComb cs (fun j => linComb (fun i => Ma i j) vs) := by
          congr 1; funext j; exact (Classical.choose_spec (hcoord j)).symm
        rw [h1, linComb_comp]
        congr 1; funext i; dsimp only [matVec]; exact finSum_congr (fun j => mul_comm _ _)
      rcases hK.has_eigenvalue hm1 Ma with ⟨lam, cs0, hcs0_ne, hcs0_eig⟩
      let E : VecSubspace K d :=
        { mem := fun v => W.mem v ∧ matVec (ρ.mat a) v = vecScale lam v
          zero_mem := ⟨W.zero_mem, by rw [matVec_zero]; funext i; exact (mul_zero lam).symm⟩
          add_mem := fun u v ⟨huW, huE⟩ ⟨hvW, hvE⟩ => ⟨W.add_mem u v huW hvW, by rw [matVec_add, huE, hvE, vecScale_add]⟩
          smul_mem := fun c v ⟨hvW, hvE⟩ => ⟨W.smul_mem c v hvW, by rw [matVec_smul, hvE, vecScale_mul, mul_comm c lam, ← vecScale_mul]⟩ }
      have hE_inv : IsAInv E := fun b hb v ⟨hvW, hvE⟩ =>
        ⟨hW_inv b hb v hvW, by
          rw [← matVec_mul, ← ρ.map_mul, hab a b ha hb, ρ.map_mul, matVec_mul, hvE, matVec_smul]⟩
      have hv0_mem : E.mem (linComb cs0 vs) :=
        ⟨(hspan _).mpr ⟨cs0, rfl⟩, by rw [← hMa cs0, hcs0_eig, linComb_smul]; rfl⟩
      have hv0_ne : linComb cs0 vs ≠ vecZero := fun h0 => hcs0_ne (funext (hind cs0 h0))
      rcases hW_min E hE_inv (fun _ hv => hv.1) with h0 | htop
      · exact False.elim (hv0_ne (h0 _ hv0_mem))
      · exact ⟨lam, fun v hv => (htop v hv).2⟩
    let v₀ := vs ⟨0, hm1⟩
    have hv₀_mem : W.mem v₀ := (hspan v₀).mpr ⟨stdBasis ⟨0, hm1⟩, linComb_stdBasis_coeff vs ⟨0, hm1⟩⟩
    have hv₀_ne : v₀ ≠ vecZero := by
      intro h0
      have h1 : linComb (stdBasis ⟨0, hm1⟩) vs = vecZero := by rw [linComb_stdBasis_coeff]; exact h0
      have h2 := hind _ h1 ⟨0, hm1⟩
      dsimp only [stdBasis] at h2; rw [if_pos rfl] at h2; exact one_ne_zero h2
    let _ : DecidablePred A.mem := Classical.decPred A.mem
    let lamFn : G → K := fun a => if ha : A.mem a then Classical.choose (hscalA a ha) else 1
    have hlam_eig : ∀ a : G, A.mem a → matVec (ρ.mat a) v₀ = vecScale (lamFn a) v₀ := by
      intro a ha
      dsimp only [lamFn]; rw [dif_pos ha]
      exact Classical.choose_spec (hscalA a ha) v₀ hv₀_mem
    have hex_i : ∃ i : Fin d, v₀ i ≠ 0 := by
      by_contra hno; apply hv₀_ne; funext i
      exact Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
    rcases hex_i with ⟨i₀, hi₀⟩
    let χ : LinearChar K A :=
      { val := lamFn
        val_one := by
          have h1 := congrFun (hlam_eig grpG.one A.one_mem) i₀
          rw [ρ.map_one, matVec_id] at h1
          dsimp only [vecScale] at h1
          exact mul_right_cancel₀ hi₀ (by rw [one_mul]; exact h1.symm)
        val_mul := fun a b ha hb => by
          have h1 := congrFun (hlam_eig (grpG.mul a b) (A.mul_mem a b ha hb)) i₀
          rw [ρ.map_mul, matVec_mul, hlam_eig b hb, matVec_smul, hlam_eig a ha, vecScale_mul, mul_comm (lamFn b)] at h1
          dsimp only [vecScale] at h1
          exact mul_right_cancel₀ hi₀ h1.symm }
    exact ⟨v₀, χ, hv₀_ne, hlam_eig⟩
  rcases hex_eigA with ⟨v₀, χ, hv₀_ne, hv₀_eig⟩
  -- Check whether χ is x-invariant: ∀ a ∈ A, χ(x⁻¹ a x) = χ(a)
  have hconjA : ∀ a : G, A.mem a → A.mem (grpG.mul (grpG.mul (grpG.inv x) a) x) := by
    intro a ha
    have h := hnorm (grpG.inv x) a ha
    rw [grp_inv_inv] at h
    exact h
  by_cases hinv_chi : ∀ a : G, A.mem a → χ.val (grpG.mul (grpG.mul (grpG.inv x) a) x) = χ.val a
  · -- Case 1: χ is x-invariant -> ρ(x) preserves the χ-eigenspace E_χ -> 1-dim G-invariant subspace -> d = 1!
    let Eχ : VecSubspace K d :=
      { mem := fun v => ∀ a : G, A.mem a → matVec (ρ.mat a) v = vecScale (χ.val a) v
        zero_mem := fun a _ => by rw [matVec_zero]; funext i; exact (mul_zero _).symm
        add_mem := fun u v hu hv a ha => by rw [matVec_add, hu a ha, hv a ha, vecScale_add]
        smul_mem := fun c v hv a ha => by rw [matVec_smul, hv a ha, vecScale_mul, mul_comm c, ← vecScale_mul] }
    have hEχ_x : ∀ v : Vec K d, Eχ.mem v → Eχ.mem (matVec (ρ.mat x) v) := by
      intro v hv a ha
      have hcomm : grpG.mul a x = grpG.mul x (grpG.mul (grpG.mul (grpG.inv x) a) x) := by
        simp only [grpG.mul_assoc]
        rw [← grpG.mul_assoc x (grpG.inv x), grpG.mul_right_inv, grpG.one_mul]
      rw [← matVec_mul, ← ρ.map_mul, hcomm, ρ.map_mul, matVec_mul,
        hv _ (hconjA a ha), hinv_chi a ha, matVec_smul]
    rcases exists_basis Eχ with ⟨m, vs, _, hind, hspan⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hme : m = 0 := by omega
      subst hme
      rcases (hspan v₀).mp hv₀_eig with ⟨cs, hcs⟩
      have h0 : linComb cs vs = vecZero := by funext i; rfl
      rw [h0] at hcs; exact hv₀_ne hcs.symm
    have hcoord : ∀ j : Fin m, ∃ cs : Fin m → K, linComb cs vs = matVec (ρ.mat x) (vs j) := fun j =>
      (hspan _).mp (hEχ_x (vs j) ((hspan _).mpr ⟨stdBasis j, linComb_stdBasis_coeff vs j⟩))
    let Mx : Mat K m := fun i j => Classical.choose (hcoord j) i
    have hMx : ∀ cs : Vec K m, linComb (matVec Mx cs) vs = matVec (ρ.mat x) (linComb cs vs) := by
      intro cs
      rw [matVec_linComb]
      have h1 : linComb cs (fun j => matVec (ρ.mat x) (vs j)) =
          linComb cs (fun j => linComb (fun i => Mx i j) vs) := by
        congr 1; funext j; exact (Classical.choose_spec (hcoord j)).symm
      rw [h1, linComb_comp]
      congr 1; funext i; dsimp only [matVec]; exact finSum_congr (fun j => mul_comm _ _)
    rcases hK.has_eigenvalue hm1 Mx with ⟨μ, cs0, hcs0_ne, hcs0_eig⟩
    let w₀ := linComb cs0 vs
    have hw₀_ne : w₀ ≠ vecZero := fun h0 => hcs0_ne (funext (hind cs0 h0))
    have hw₀_x : matVec (ρ.mat x) w₀ = vecScale μ w₀ := by
      dsimp only [w₀]; rw [← hMx cs0, hcs0_eig, linComb_smul]; rfl
    have hw₀_A : ∀ a : G, A.mem a → matVec (ρ.mat a) w₀ = vecScale (χ.val a) w₀ :=
      (hspan w₀).mpr ⟨cs0, rfl⟩
    have hw₀_xpow : ∀ k : Nat, matVec (ρ.mat (grpPow grpG x k)) w₀ = vecScale (μ ^ k) w₀ := by
      intro k
      induction k with
      | zero => dsimp only [grpPow]; rw [ρ.map_one, matVec_id, pow_zero, vecScale_one]
      | succ k ih =>
        dsimp only [grpPow]
        rw [ρ.map_mul, matVec_mul, ih, matVec_smul, hw₀_x, vecScale_mul, pow_succ, mul_comm]
    -- Every g ∈ G acts on w₀ by a scalar!
    have hw₀_G : ∀ g : G, ∃ c : K, matVec (ρ.mat g) w₀ = vecScale c w₀ := by
      intro g
      refine ⟨μ ^ (Tx.idx g).1 * χ.val (Tx.sub g), ?_⟩
      conv_lhs => rw [Tx.decomp g]
      rw [ρ.map_mul, matVec_mul, hw₀_A _ (Tx.sub_mem g), matVec_smul, hw₀_xpow, vecScale_mul, mul_comm]
    let W1 : VecSubspace K d :=
      { mem := fun v => ∃ c : K, v = vecScale c w₀
        zero_mem := ⟨0, (vecScale_zero w₀).symm⟩
        add_mem := fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, vecAdd_scale]⟩
        smul_mem := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, vecScale_mul]⟩ }
    have hW1_inv : IsGInvSubspace ρ W1 := fun g _ ⟨c, hc⟩ => by
      rcases hw₀_G g with ⟨cg, hcg⟩
      exact ⟨c * cg, by rw [hc, matVec_smul, hcg, vecScale_mul]⟩
    have hW1_top : ∀ v : Vec K d, W1.mem v := by
      rcases hirr.2 W1 hW1_inv with h0 | htop
      · exact False.elim (hw₀_ne (h0 w₀ ⟨1, (vecScale_one w₀).symm⟩))
      · exact htop
    -- Therefore ρ is 1-dimensional (monomial with H = G, m = 1)
    let Htop : Subgroup grpG :=
      { mem := fun _ => True, one_mem := trivial, mul_mem := fun _ _ _ _ => trivial, inv_mem := fun _ _ => trivial }
    let Ttop : Transversal Htop 1 :=
      { rep := fun _ => grpG.one, idx := fun _ => ⟨0, by decide⟩, sub := fun g => g,
        sub_mem := fun _ => trivial, decomp := fun g => (grpG.one_mul g).symm,
        unique := fun i h _ => ⟨Fin.ext (by have := i.2; omega), grpG.one_mul h⟩ }
    let lamG : G → K := fun g => Classical.choose (hw₀_G g)
    have hlamG : ∀ g : G, matVec (ρ.mat g) w₀ = vecScale (lamG g) w₀ :=
      fun g => Classical.choose_spec (hw₀_G g)
    have hex_i : ∃ i : Fin d, w₀ i ≠ 0 := by
      by_contra hno; apply hw₀_ne; funext i
      exact Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
    rcases hex_i with ⟨i₀, hi₀⟩
    let χG : LinearChar K Htop :=
      { val := lamG
        val_one := by
          have h1 := congrFun (hlamG grpG.one) i₀
          rw [ρ.map_one, matVec_id] at h1
          dsimp only [vecScale] at h1
          exact mul_right_cancel₀ hi₀ (by rw [one_mul]; exact h1.symm)
        val_mul := fun a b _ _ => by
          have h1 := congrFun (hlamG (grpG.mul a b)) i₀
          rw [ρ.map_mul, matVec_mul, hlamG b, matVec_smul, hlamG a, vecScale_mul, mul_comm (lamG b)] at h1
          dsimp only [vecScale] at h1
          exact mul_right_cancel₀ hi₀ h1.symm }
    refine ⟨Htop, 1, Ttop, χG, indRep Htop Ttop χG, fun _ => rfl, ⟨?_⟩⟩
    -- Linear isomorphism Vec K d ≃ Vec K 1 via w₀
    let toF : Vec K d → Vec K 1 := fun v _ => v i₀ * (w₀ i₀)⁻¹
    let invF : Vec K 1 → Vec K d := fun u => vecScale (u ⟨0, by decide⟩) w₀
    refine
      { toFun := toF
        invFun := invF
        left_inv := fun v => by
          rcases hW1_top v with ⟨c, hc⟩
          dsimp only [toF, invF]
          rw [hc]
          dsimp only [vecScale]
          rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
        right_inv := fun u => by
          funext i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
          subst hi
          dsimp only [toF, invF, vecScale]
          rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
        map_add := fun u v => by funext i; dsimp only [toF, vecAdd]; rw [add_mul]
        map_smul := fun c v => by funext i; dsimp only [toF, vecScale]; rw [mul_assoc]
        intertwine := fun g v => by
          rcases hW1_top v with ⟨c, hc⟩
          funext i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
          subst hi
          rw [hc, matVec_smul, hlamG g, vecScale_mul]
          dsimp only [toF, vecScale, indRep, indMat, matVec, Ttop, χG]
          rw [finSum_succ]
          change (c * lamG g) * w₀ i₀ * (w₀ i₀)⁻¹ =
            (if (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩ then lamG (grpG.mul g grpG.one) else 0) *
              (c * w₀ i₀ * (w₀ i₀)⁻¹) + 0
          rw [if_pos rfl, grpG.mul_one, add_zero, mul_assoc (c * lamG g), mul_inv_cancel₀ hi₀,
            mul_one, mul_assoc c, mul_inv_cancel₀ hi₀, mul_one, mul_comm] }
  · -- Case 2: χ is NOT x-invariant -> F : indRep A Tx χ ≃ ρ!
    have hex_a0 : ∃ a₀ : G, A.mem a₀ ∧ χ.val (grpG.mul (grpG.mul (grpG.inv x) a₀) x) ≠ χ.val a₀ := by
      by_contra hno; apply hinv_chi; intro a ha
      exact Classical.byContradiction (fun hne => hno ⟨a, ha, hne⟩)
    rcases hex_a0 with ⟨a₀, ha₀, hne_a0⟩
    -- Define F : Vec K p → Vec K d sending e_k ↦ ρ(x^k) v₀
    let basisV : Fin p → Vec K d := fun k => matVec (ρ.mat (grpPow grpG x k.1)) v₀
    -- Check that basisV k is a nonzero eigenvector of A with character χ_k(a) = χ(x^{-k} a x^k)
    have hbasis_eig : ∀ (k : Fin p) (a : G), A.mem a →
        matVec (ρ.mat a) (basisV k) =
        vecScale (χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a) (grpPow grpG x k.1))) (basisV k) := by
      intro k a ha
      have hconj_k : A.mem (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a) (grpPow grpG x k.1)) := by
        have h := hnorm (grpG.inv (grpPow grpG x k.1)) a ha
        rw [grp_inv_inv] at h
        exact h
      have hcomm : grpG.mul a (grpPow grpG x k.1) =
          grpG.mul (grpPow grpG x k.1) (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a) (grpPow grpG x k.1)) := by
        simp only [grpG.mul_assoc]
        rw [← grpG.mul_assoc (grpPow grpG x k.1) (grpG.inv _), grpG.mul_right_inv, grpG.one_mul]
      dsimp only [basisV]
      rw [← matVec_mul, ← ρ.map_mul, hcomm, ρ.map_mul, matVec_mul, hv₀_eig _ hconj_k, matVec_smul]
    have hbasis_ne : ∀ k : Fin p, basisV k ≠ vecZero := by
      intro k h0
      apply hv₀_ne
      have h1 := congrArg (matVec (ρ.mat (grpG.inv (grpPow grpG x k.1)))) h0
      dsimp only [basisV] at h1
      rw [← matVec_mul, ← ρ.map_mul, grpG.mul_left_inv, ρ.map_one, matVec_id, matVec_zero] at h1
      exact h1
    -- Show the p conjugate characters are pairwise distinct (since p is prime and χ ≠ χ^x)
    have hchi_distinct : ∀ j k : Fin p, j ≠ k →
        ∃ a : G, A.mem a ∧
          χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x j.1)) a) (grpPow grpG x j.1)) ≠
          χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a) (grpPow grpG x k.1)) := by
      -- Stabilizer of χ in Z/pZ is a subgroup not containing 1, hence {0}!
      have hstab : ∀ r : Nat, 1 ≤ r → r < p →
          ¬ (∀ a : G, A.mem a → χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x r)) a) (grpPow grpG x r)) = χ.val a) := by
        intro r hr1 hrp hfix
        -- Since p is prime and 1 ≤ r < p, gcd(r, p) = 1, so ∃ u, (r * u) % p = 1!
        -- In fact, in cyclic group Z/pZ, r generates Z/pZ, so ∃ u < p, (r * u) % p = 1
        have hex_u : ∃ u : Nat, (r * u) % p = 1 := by
          let cycP := cyclicGrp p (Nat.le_trans (by decide) hp.1)
          have hr_ne : (⟨r, hrp⟩ : Fin p) ≠ cycP.one := fun h => by
            have := congrArg Fin.val h; dsimp only [cycP, cyclicGrp] at this; omega
          have hord_r := prime_grp_order cycP hp ⟨r, hrp⟩ hr_ne
          have hinj_r : Function.Injective (fun u : Fin p => grpPow cycP ⟨r, hrp⟩ u.1) := by
            intro u₁ u₂ hu
            apply Fin.ext
            by_contra hne
            dsimp only at hu
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have h2 : u₂.1 = u₁.1 + (u₂.1 - u₁.1) := by omega
              rw [h2, grpPow_add] at hu
              have h0 : grpPow cycP ⟨r, hrp⟩ (u₂.1 - u₁.1) = cycP.one := by
                apply grp_mul_left_cancel cycP (a := grpPow cycP ⟨r, hrp⟩ u₁.1)
                rw [cycP.mul_one]; exact hu.symm
              exact hord_r.2 (u₂.1 - u₁.1) (by omega) (by have := u₂.2; omega) h0
            · have h2 : u₁.1 = u₂.1 + (u₁.1 - u₂.1) := by omega
              rw [h2, grpPow_add] at hu
              have h0 : grpPow cycP ⟨r, hrp⟩ (u₁.1 - u₂.1) = cycP.one := by
                apply grp_mul_left_cancel cycP (a := grpPow cycP ⟨r, hrp⟩ u₂.1)
                rw [cycP.mul_one]; exact hu
              exact hord_r.2 (u₁.1 - u₂.1) (by omega) (by have := u₁.2; omega) h0
          rcases fin_inj_surj _ hinj_r ⟨1, hp.1⟩ with ⟨u, hu⟩
          refine ⟨u.1, ?_⟩
          have hpow_cyc : ∀ t : Nat, (grpPow cycP ⟨r, hrp⟩ t).1 = (r * t) % p := by
            intro t
            induction t with
            | zero => simp [grpPow, cycP, cyclicGrp]
            | succ t iht =>
              dsimp only [grpPow, cycP, cyclicGrp] at iht ⊢
              rw [iht, Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm]
          have h1 := congrArg Fin.val hu
          rw [hpow_cyc u.1] at h1
          exact h1
        rcases hex_u with ⟨u, hu⟩
        -- Since r fixes χ, r * u fixes χ; and since x^p ∈ A (which is abelian!), x^p fixes χ!
        have hfix_mul : ∀ t : Nat, ∀ a : G, A.mem a →
            χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (r * t))) a) (grpPow grpG x (r * t))) = χ.val a := by
          intro t
          induction t with
          | zero =>
            intro a _
            dsimp only [Nat.mul_zero, grpPow]
            rw [grp_inv_one, grpG.one_mul, grpG.mul_one]
          | succ t iht =>
            intro a ha
            rw [Nat.mul_succ, grpPow_add, grp_inv_mul]
            have h1 : grpG.mul (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x r)) (grpG.inv (grpPow grpG x (r * t)))) a)
                (grpG.mul (grpPow grpG x (r * t)) (grpPow grpG x r)) =
                grpG.mul (grpG.mul (grpG.inv (grpPow grpG x r))
                  (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (r * t))) a) (grpPow grpG x (r * t))))
                  (grpPow grpG x r) := by
              simp only [grpG.mul_assoc]
            rw [h1]
            have hinner : A.mem (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (r * t))) a) (grpPow grpG x (r * t))) := by
              have h := hnorm (grpG.inv (grpPow grpG x (r * t))) a ha
              rw [grp_inv_inv] at h; exact h
            rw [hfix _ hinner, iht a ha]
        -- Also x^(p * q) ∈ A fixes χ because A is abelian!
        have hxp_fix : ∀ (q : Nat) (a : G), A.mem a →
            grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (p * q))) a) (grpPow grpG x (p * q)) = a := by
          intro q a ha
          have hmem_pq : A.mem (grpPow grpG x (p * q)) := by
            induction q with
            | zero => exact A.one_mem
            | succ q ihq => rw [Nat.mul_succ, grpPow_add]; exact A.mul_mem _ _ ihq hxp_mem
          rw [hab _ _ (A.inv_mem _ hmem_pq) ha, grpG.mul_assoc, grpG.mul_left_inv, grpG.mul_one]
        -- Write r * u = p * q + 1
        have hdiv_eq : r * u = p * (r * u / p) + 1 := by
          have h := Nat.div_add_mod (r * u) p
          rw [hu] at h; exact h.symm
        have hfix1 : χ.val (grpG.mul (grpG.mul (grpG.inv x) a₀) x) = χ.val a₀ := by
          have h := hfix_mul u a₀ ha₀
          rw [hdiv_eq, grpPow_add, grp_inv_mul] at h
          have hpow1 : grpPow grpG x 1 = x := by dsimp only [grpPow]; exact grpG.mul_one x
          rw [hpow1] at h
          have hrearr : grpG.mul (grpG.mul (grpG.mul (grpG.inv x) (grpG.inv (grpPow grpG x (p * (r * u / p))))) a₀)
              (grpG.mul (grpPow grpG x (p * (r * u / p))) x) =
              grpG.mul (grpG.mul (grpG.inv x)
                (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (p * (r * u / p)))) a₀)
                  (grpPow grpG x (p * (r * u / p))))) x := by
            simp only [grpG.mul_assoc]
          rw [hrearr, hxp_fix (r * u / p) a₀ ha₀] at h
          exact h
        exact hne_a0 hfix1
      intro j k hjk
      by_contra hno
      have hall_eq : ∀ a : G, A.mem a →
          χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x j.1)) a) (grpPow grpG x j.1)) =
          χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a) (grpPow grpG x k.1)) :=
        fun a ha => Classical.byContradiction (fun hne => hno ⟨a, ha, hne⟩)
      rcases Nat.lt_or_gt_of_ne (fun hv => hjk (Fin.ext hv)) with hlt | hgt
      · apply hstab (k.1 - j.1) (by omega) (by have := k.2; omega)
        intro a ha
        let a' := grpG.mul (grpG.mul (grpPow grpG x j.1) a) (grpG.inv (grpPow grpG x j.1))
        have ha' : A.mem a' := hnorm _ a ha
        have h1 := hall_eq a' ha'
        have hlhs : grpG.mul (grpG.mul (grpG.inv (grpPow grpG x j.1)) a') (grpPow grpG x j.1) = a := by
          dsimp only [a']; simp only [grpG.mul_assoc]
          rw [← grpG.mul_assoc (grpG.inv (grpPow grpG x j.1)) (grpPow grpG x j.1), grpG.mul_left_inv,
            grpG.one_mul, grpG.mul_one]
        have hrhs : grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a') (grpPow grpG x k.1) =
            grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (k.1 - j.1))) a) (grpPow grpG x (k.1 - j.1)) := by
          have hk_eq : k.1 = j.1 + (k.1 - j.1) := by omega
          conv_lhs => rw [hk_eq, grpPow_add, grp_inv_mul]
          dsimp only [a']; simp only [grpG.mul_assoc]
          congr 1
          rw [← grpG.mul_assoc (grpG.inv (grpPow grpG x j.1)) (grpPow grpG x j.1), grpG.mul_left_inv,
            grpG.one_mul, ← grpG.mul_assoc (grpG.inv (grpPow grpG x j.1)) (grpPow grpG x j.1),
            grpG.mul_left_inv, grpG.one_mul]
        rw [hlhs, hrhs] at h1
        exact h1.symm
      · apply hstab (j.1 - k.1) (by omega) (by have := j.2; omega)
        intro a ha
        let a' := grpG.mul (grpG.mul (grpPow grpG x k.1) a) (grpG.inv (grpPow grpG x k.1))
        have ha' : A.mem a' := hnorm _ a ha
        have h1 := hall_eq a' ha'
        have hrhs : grpG.mul (grpG.mul (grpG.inv (grpPow grpG x k.1)) a') (grpPow grpG x k.1) = a := by
          dsimp only [a']; simp only [grpG.mul_assoc]
          rw [← grpG.mul_assoc (grpG.inv (grpPow grpG x k.1)) (grpPow grpG x k.1), grpG.mul_left_inv,
            grpG.one_mul, grpG.mul_one]
        have hlhs : grpG.mul (grpG.mul (grpG.inv (grpPow grpG x j.1)) a') (grpPow grpG x j.1) =
            grpG.mul (grpG.mul (grpG.inv (grpPow grpG x (j.1 - k.1))) a) (grpPow grpG x (j.1 - k.1)) := by
          have hj_eq : j.1 = k.1 + (j.1 - k.1) := by omega
          conv_lhs => rw [hj_eq, grpPow_add, grp_inv_mul]
          dsimp only [a']; simp only [grpG.mul_assoc]
          congr 1
          rw [← grpG.mul_assoc (grpG.inv (grpPow grpG x k.1)) (grpPow grpG x k.1), grpG.mul_left_inv,
            grpG.one_mul, ← grpG.mul_assoc (grpG.inv (grpPow grpG x k.1)) (grpPow grpG x k.1),
            grpG.mul_left_inv, grpG.one_mul]
        rw [hlhs, hrhs] at h1
        exact h1
    -- Linear independence of eigenvectors for pairwise distinct characters of A
    have hbasis_ind : LinIndep basisV := by
      -- Prove by strong induction on support size of cs!
      let _ := Classical.decEq K
      have hsup : ∀ (m : Nat) (cs : Fin p → K),
          ((List.finRange p).filter (fun k => decide (cs k ≠ 0))).length ≤ m →
          linComb cs basisV = vecZero → ∀ k, cs k = 0 := by
        intro m
        induction m with
        | zero =>
          intro cs hlen _ k
          by_contra hne
          have hmem : k ∈ (List.finRange p).filter (fun j => decide (cs j ≠ 0)) :=
            List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hne⟩
          have hpos := List.length_pos_of_mem hmem
          omega
        | succ m ih =>
          intro cs hlen hzero
          let supp := (List.finRange p).filter (fun j => decide (cs j ≠ 0))
          cases hsupp : supp with
          | nil =>
            intro k; by_contra hne
            have hmem : k ∈ supp := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hne⟩
            rw [hsupp] at hmem; exact List.not_mem_nil hmem
          | cons k0 rest =>
            cases rest with
            | nil =>
              -- Only k0 can be nonzero: cs k0 • basisV k0 = 0 → cs k0 = 0
              have hk0_only : ∀ j : Fin p, j ≠ k0 → cs j = 0 := by
                intro j hne
                by_contra hnz
                have hmem : j ∈ supp := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hnz⟩
                rw [hsupp] at hmem
                rcases List.mem_cons.mp hmem with rfl | hnil
                · exact hne rfl
                · exact List.not_mem_nil hnil
              have hsingle : linComb cs basisV = vecScale (cs k0) (basisV k0) := by
                funext i; dsimp only [linComb, vecScale]
                rw [finSum_single k0 (fun j => cs j * basisV j i) (fun j hj => by rw [hk0_only j hj, zero_mul])]
              rw [hsingle] at hzero
              have hk0_zero : cs k0 = 0 := by
                by_contra hnz
                apply hbasis_ne k0
                funext i
                have hi := congrFun hzero i
                dsimp only [vecScale, vecZero] at hi
                exact (mul_eq_zero.mp hi).resolve_left hnz
              intro k
              by_cases hk : k = k0
              · rw [hk]; exact hk0_zero
              · exact hk0_only k hk
            | cons k1 rest2 =>
              -- k0 ≠ k1 both in supp; pick a ∈ A separating their characters
              have hnd : supp.Nodup := list_nodup_filter _ (List.nodup_finRange p)
              rw [hsupp] at hnd
              have hk01 : k0 ≠ k1 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
              rcases hchi_distinct k0 k1 hk01 with ⟨a, ha, hchi_ne⟩
              let lam : Fin p → K := fun j =>
                χ.val (grpG.mul (grpG.mul (grpG.inv (grpPow grpG x j.1)) a) (grpPow grpG x j.1))
              let cs' : Fin p → K := fun j => (lam j - lam k0) * cs j
              have hzero' : linComb cs' basisV = vecZero := by
                have h1 := congrArg (matVec (ρ.mat a)) hzero
                rw [matVec_linComb, matVec_zero] at h1
                have h2 : matVec (ρ.mat a) (linComb cs basisV) = linComb (fun j => lam j * cs j) basisV := by
                  rw [matVec_linComb]
                  funext i; dsimp only [linComb]
                  apply finSum_congr; intro j
                  rw [hbasis_eig j a ha]
                  dsimp only [vecScale]
                  rw [← mul_assoc, mul_comm (cs j), mul_assoc]
                have h3 : linComb (fun j => lam j * cs j) basisV = vecZero := by
                  rw [← h2, hzero, matVec_zero]
                have h4 : linComb (fun j => lam k0 * cs j) basisV = vecZero := by
                  rw [← linComb_smul, hzero]; funext i; dsimp only [vecScale, vecZero]; exact mul_zero _
                funext i
                have hi3 := congrFun h3 i
                have hi4 := congrFun h4 i
                dsimp only [linComb, vecZero, cs'] at hi3 hi4 ⊢
                have hsub : finSum (fun j => (lam j - lam k0) * cs j * basisV j i) =
                    finSum (fun j => lam j * cs j * basisV j i) - finSum (fun j => lam k0 * cs j * basisV j i) := by
                  rw [sub_eq_add_neg, ← neg_one_mul, ← finSum_mul_left, ← finSum_add]
                  exact finSum_congr (fun j => by rw [sub_mul, sub_mul, sub_eq_add_neg, neg_one_mul])
                rw [hsub, hi3, hi4, sub_self]
              have hlen' : ((List.finRange p).filter (fun j => decide (cs' j ≠ 0))).length ≤ m := by
                have hsub : ∀ j ∈ (List.finRange p).filter (fun j => decide (cs' j ≠ 0)),
                    j ∈ supp.erase k0 := by
                  intro j hj
                  have hnz' : cs' j ≠ 0 := of_decide_eq_true (List.mem_filter.mp hj).2
                  have hj_ne : j ≠ k0 := by
                    intro heq; subst heq; dsimp only [cs'] at hnz'; rw [sub_self, zero_mul] at hnz'; exact hnz' rfl
                  have hj_nz : cs j ≠ 0 := by
                    intro h0; dsimp only [cs'] at hnz'; rw [h0, mul_zero] at hnz'; exact hnz' rfl
                  exact (List.mem_erase_of_ne hj_ne).mpr (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj_nz⟩)
                have hle_nd : ∀ (L1 L2 : List (Fin p)), L1.Nodup → (∀ z ∈ L1, z ∈ L2) → L1.length ≤ L2.length := by
                  intro L1
                  induction L1 with
                  | nil => intro _ _ _; exact Nat.zero_le _
                  | cons z zs ihz =>
                    intro L2 hnd1 hsub1
                    rcases List.nodup_cons.mp hnd1 with ⟨hz_not, hnd_zs⟩
                    have hz_in : z ∈ L2 := hsub1 z List.mem_cons_self
                    have hle2 := ihz (L2.erase z) hnd_zs (fun w hw =>
                      (List.mem_erase_of_ne (fun (h : w = z) => hz_not (h ▸ hw))).mpr (hsub1 w (List.mem_cons_of_mem z hw)))
                    rw [List.length_erase_of_mem hz_in] at hle2
                    have hpos := List.length_pos_of_mem hz_in
                    simp only [List.length_cons]
                    omega
                have hle1 := hle_nd _ _ (list_nodup_filter _ (List.nodup_finRange p)) hsub
                have hk0_in : k0 ∈ supp := by rw [hsupp]; exact List.mem_cons_self
                rw [List.length_erase_of_mem hk0_in] at hle1
                have hlen_supp : supp.length ≤ m + 1 := hlen
                have hpos_supp : 0 < supp.length := List.length_pos_of_mem hk0_in
                omega
              have hall' := ih cs' hlen' hzero'
              have hk1_zero : cs k1 = 0 := by
                have h := hall' k1
                dsimp only [cs'] at h
                exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hchi_ne.symm)
              have hk1_in : k1 ∈ supp := by rw [hsupp]; exact List.mem_cons_of_mem k0 List.mem_cons_self
              have hk1_nz : cs k1 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hk1_in).2
              exact False.elim (hk1_nz hk1_zero)
      intro cs hzero
      exact hsup p cs (by
        have hle := List.length_filter_le (fun k => decide (cs k ≠ 0)) (List.finRange p)
        rw [List.length_finRange] at hle; exact hle) hzero
    -- F : Vec K p → Vec K d intertwines indRep A Tx χ with ρ
    let F : LinMap K p d :=
      { toFun := fun cs => linComb cs basisV
        map_add := fun u v => (linComb_add u v basisV).symm
        map_smul := fun c v => (linComb_smul c v basisV).symm }
    have hF_int : ∀ (g : G) (cs : Vec K p),
        F.toFun (matVec ((indRep A Tx χ).mat g) cs) = matVec (ρ.mat g) (F.toFun cs) := by
      intro g cs
      rw [vec_eq_linComb_stdBasis cs, matVec_linComb, linMap_linComb, linMap_linComb, matVec_linComb]
      congr 1; funext j
      rw [indRep_stdBasis, F.map_smul]
      dsimp only [F]
      rw [linComb_stdBasis_coeff, linComb_stdBasis_coeff]
      dsimp only [basisV]
      rw [← matVec_mul, ← ρ.map_mul]
      have hdec := Tx.decomp (grpG.mul g (Tx.rep j))
      dsimp only [Tx] at hdec ⊢
      conv_rhs => rw [hdec]
      rw [ρ.map_mul, matVec_mul, hv₀_eig _ (Tx.sub_mem _), matVec_smul]
    have hF_inj : Function.Injective F.toFun := by
      intro c₁ c₂ h
      have h0 : linComb (fun j => c₁ j - c₂ j) basisV = vecZero := by
        funext i
        have hi := congrFun h i
        dsimp only [F, linComb, vecZero] at hi ⊢
        have hsub : finSum (fun j => (c₁ j - c₂ j) * basisV j i) =
            finSum (fun j => c₁ j * basisV j i) - finSum (fun j => c₂ j * basisV j i) := by
          rw [sub_eq_add_neg, ← neg_one_mul, ← finSum_mul_left, ← finSum_add]
          exact finSum_congr (fun j => by rw [sub_mul, sub_eq_add_neg, neg_one_mul])
        rw [hsub, hi, sub_self]
      funext j
      exact sub_eq_zero.mp (hbasis_ind _ h0 j)
    let imF : VecSubspace K d :=
      { mem := fun w => ∃ cs : Vec K p, F.toFun cs = w
        zero_mem := ⟨vecZero, linMap_zero F⟩
        add_mem := fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨vecAdd u v, by rw [F.map_add, hu, hv]⟩
        smul_mem := fun c _ ⟨v, hv⟩ => ⟨vecScale c v, by rw [F.map_smul, hv]⟩ }
    have himF_inv : IsGInvSubspace ρ imF := fun g _ ⟨cs, hcs⟩ =>
      ⟨matVec ((indRep A Tx χ).mat g) cs, by rw [hF_int, hcs]⟩
    have hF_surj : Function.Surjective F.toFun := by
      rcases hirr.2 imF himF_inv with h0 | htop
      · have hv0_im : imF.mem v₀ := ⟨stdBasis ⟨0, Nat.lt_of_lt_of_le (by decide) hp.1⟩, by
          dsimp only [F]; rw [linComb_stdBasis_coeff]; dsimp only [basisV, grpPow]; rw [ρ.map_one, matVec_id]⟩
        exact False.elim (hv₀_ne (h0 v₀ hv0_im))
      · exact htop
    let invF : Vec K d → Vec K p := fun w => Classical.choose (hF_surj w)
    have hright : ∀ w, F.toFun (invF w) = w := fun w => Classical.choose_spec (hF_surj w)
    have hleft : ∀ cs, invF (F.toFun cs) = cs := fun cs => hF_inj (hright (F.toFun cs))
    have eIso : RepIso (indRep A Tx χ) ρ :=
      { toFun := F.toFun, invFun := invF, left_inv := hleft, right_inv := hright,
        map_add := F.map_add, map_smul := F.map_smul, intertwine := hF_int }
    exact ⟨A, p, Tx, χ, indRep A Tx χ, fun _ => rfl, ⟨repIso_symm eIso⟩⟩

-- ============================================================================
-- Section 4b: Outer Tensor Product and M-Group Closure under Direct Products
-- ============================================================================

private def finPairIdx {d₁ d₂ : Nat} (i : Fin d₁) (j : Fin d₂) : Fin (d₁ * d₂) :=
  ⟨i.1 * d₂ + j.1, by
    have h1 : (i.1 + 1) * d₂ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) h1⟩

private def finPairFst {d₁ d₂ : Nat} (k : Fin (d₁ * d₂)) : Fin d₁ :=
  ⟨k.1 / d₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm d₁ d₂))⟩

private def finPairSnd {d₁ d₂ : Nat} (k : Fin (d₁ * d₂)) : Fin d₂ :=
  ⟨k.1 % d₂, Nat.mod_lt k.1 (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2))⟩

private theorem finPairFst_idx {d₁ d₂ : Nat} (i : Fin d₁) (j : Fin d₂) :
    finPairFst (finPairIdx i j) = i := by
  have hd₂ : 0 < d₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  apply Fin.ext
  dsimp only [finPairFst, finPairIdx]
  rw [Nat.mul_comm, Nat.mul_add_div hd₂, Nat.div_eq_of_lt j.2, Nat.add_zero]

private theorem finPairSnd_idx {d₁ d₂ : Nat} (i : Fin d₁) (j : Fin d₂) :
    finPairSnd (finPairIdx i j) = j := by
  apply Fin.ext
  dsimp only [finPairSnd, finPairIdx]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

private theorem finPairIdx_fst_snd {d₁ d₂ : Nat} (k : Fin (d₁ * d₂)) :
    finPairIdx (finPairFst k) (finPairSnd k) = k := by
  apply Fin.ext
  dsimp only [finPairIdx, finPairFst, finPairSnd]
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem finSum_prod {K : Type} [Field K] {d₁ d₂ : Nat} (f : Fin d₁ → Fin d₂ → K) :
    finSum (fun k : Fin (d₁ * d₂) => f (finPairFst k) (finPairSnd k)) =
    finSum (fun i : Fin d₁ => finSum (fun j : Fin d₂ => f i j)) := by
  induction d₁ with
  | zero =>
    have h1 : finSum (fun k : Fin (0 * d₂) => f (finPairFst k) (finPairSnd k)) = 0 := by
      rw [finSum_congr (fun k => False.elim (Nat.not_lt_zero k.1 (by simpa using k.2)))]
      exact finSum_zero
    rw [h1]; rfl
  | succ m ih =>
    have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → K),
        finSum g = finSum (fun i : Fin a => g ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) +
                   finSum (fun j : Fin b => g ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩) := by
      intro a b
      induction b with
      | zero =>
        intro g
        change finSum g = finSum (fun i : Fin a => g ⟨i.1, _⟩) + 0
        rw [add_zero]
        exact finSum_congr (fun i => by congr 1)
      | succ b ihb =>
        intro g
        have h1 : finSum g = finSum (fun k : Fin (a + b) => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩) +
            g ⟨a + b, Nat.lt_succ_self (a + b)⟩ := finSum_snoc g
        have h2 := ihb (fun k : Fin (a + b) => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
        have h3 : finSum (fun j : Fin (b + 1) => g ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩) =
            finSum (fun j : Fin b => g ⟨a + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 a)⟩) +
            g ⟨a + b, Nat.lt_succ_self (a + b)⟩ := finSum_snoc _
        rw [h1, h2, h3, add_assoc]
    have hm_eq : (m + 1) * d₂ = m * d₂ + d₂ := by rw [Nat.add_mul, Nat.one_mul]
    let toAdd : Fin ((m + 1) * d₂) → Fin (m * d₂ + d₂) := fun k => ⟨k.1, Nat.lt_of_lt_of_eq k.2 hm_eq⟩
    let ofAdd : Fin (m * d₂ + d₂) → Fin ((m + 1) * d₂) := fun k => ⟨k.1, Nat.lt_of_lt_of_eq k.2 hm_eq.symm⟩
    have hbij : finSum (fun k : Fin ((m + 1) * d₂) => f (finPairFst k) (finPairSnd k)) =
        finSum (fun k : Fin (m * d₂ + d₂) => f (finPairFst (ofAdd k)) (finPairSnd (ofAdd k))) :=
      finSum_bij toAdd ofAdd (fun _ => rfl) (fun _ => rfl) (fun k => f (finPairFst (ofAdd k)) (finPairSnd (ofAdd k)))
    rw [hbij, hsplit (m * d₂) d₂, finSum_snoc]
    congr 1
    · rw [← ih (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)]
      apply finSum_congr; intro k
      rfl
    · apply finSum_congr; intro j
      have hd₂ : 0 < d₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      have hfst : finPairFst (d₁ := m + 1) (d₂ := d₂) (ofAdd ⟨m * d₂ + j.1, Nat.add_lt_add_left j.2 (m * d₂)⟩) =
          ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp only [finPairFst, ofAdd]
        rw [Nat.mul_comm, Nat.mul_add_div hd₂, Nat.div_eq_of_lt j.2, Nat.add_zero]
      have hsnd : finPairSnd (d₁ := m + 1) (d₂ := d₂) (ofAdd ⟨m * d₂ + j.1, Nat.add_lt_add_left j.2 (m * d₂)⟩) = j := by
        apply Fin.ext; dsimp only [finPairSnd, ofAdd]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      rw [hfst, hsnd]

private theorem finSum_prod_fn {K : Type} [Field K] {d₁ d₂ : Nat} (g : Fin (d₁ * d₂) → K) :
    finSum g = finSum (fun i : Fin d₁ => finSum (fun j : Fin d₂ => g (finPairIdx i j))) := by
  have h1 : finSum g = finSum (fun k : Fin (d₁ * d₂) => g (finPairIdx (finPairFst k) (finPairSnd k))) :=
    finSum_congr (fun k => by rw [finPairIdx_fst_snd])
  rw [h1]
  exact finSum_prod (fun i j => g (finPairIdx i j))

private def kroneckerRep {K G H : Type} [Field K] {n m d₁ d₂ : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m}
    (ρ₁ : MatRep K grpG d₁) (ρ₂ : MatRep K grpH d₂) :
    MatRep K (prodGrp grpG grpH) (d₁ * d₂) where
  mat gh i j := ρ₁.mat gh.1 (finPairFst i) (finPairFst j) * ρ₂.mat gh.2 (finPairSnd i) (finPairSnd j)
  map_one := by
    funext i j
    dsimp only [prodGrp, matId]
    rw [ρ₁.map_one, ρ₂.map_one]
    dsimp only [matId]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg hij]
      by_cases hf : finPairFst i = finPairFst j
      · have hs : finPairSnd i ≠ finPairSnd j := fun h => hij (by
          rw [← finPairIdx_fst_snd i, ← finPairIdx_fst_snd j, hf, h])
        rw [if_pos hf, if_neg hs, mul_zero]
      · rw [if_neg hf, zero_mul]
  map_mul gh₁ gh₂ := by
    funext i j
    dsimp only [prodGrp, matMul]
    rw [ρ₁.map_mul, ρ₂.map_mul]
    dsimp only [matMul]
    rw [finSum_prod (f := fun a b =>
      (ρ₁.mat gh₁.1 (finPairFst i) a * ρ₂.mat gh₁.2 (finPairSnd i) b) *
      (ρ₁.mat gh₂.1 a (finPairFst j) * ρ₂.mat gh₂.2 b (finPairSnd j)))]
    rw [← finSum_mul_right]
    apply finSum_congr; intro a
    rw [← finSum_mul_left]
    apply finSum_congr; intro b
    exact (mul_mul_mul_comm _ _ _ _).symm

private def kroneckerRep_iso {K G H : Type} [Field K] {n m d₁ d₂ d₁' d₂' : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m}
    {ρ₁ : MatRep K grpG d₁} {ρ₁' : MatRep K grpG d₁'}
    {ρ₂ : MatRep K grpH d₂} {ρ₂' : MatRep K grpH d₂'}
    (e₁ : RepIso ρ₁ ρ₁') (e₂ : RepIso ρ₂ ρ₂') :
    RepIso (kroneckerRep ρ₁ ρ₂) (kroneckerRep ρ₁' ρ₂') := by
  let A₁ : Fin d₁' → Fin d₁ → K := fun i' i => e₁.toFun (stdBasis i) i'
  let B₁ : Fin d₁ → Fin d₁' → K := fun i i' => e₁.invFun (stdBasis i') i
  let A₂ : Fin d₂' → Fin d₂ → K := fun j' j => e₂.toFun (stdBasis j) j'
  let B₂ : Fin d₂ → Fin d₂' → K := fun j j' => e₂.invFun (stdBasis j') j
  have hA₁ : ∀ v i', e₁.toFun v i' = finSum (fun i => A₁ i' i * v i) := fun v i' => by
    have hv := vec_eq_linComb_stdBasis v
    have h1 : e₁.toFun v = linComb v (fun i => e₁.toFun (stdBasis i)) := by
      conv_lhs => rw [hv]
      let L : LinMap K d₁ d₁' := ⟨e₁.toFun, e₁.map_add, e₁.map_smul⟩
      exact linMap_linComb L v stdBasis
    rw [h1]; dsimp only [linComb, A₁]; exact finSum_congr (fun i => mul_comm _ _)
  have hB₁ : ∀ w i, e₁.invFun w i = finSum (fun i' => B₁ i i' * w i') := fun w i => by
    let e₁' := repIso_symm e₁
    have hw := vec_eq_linComb_stdBasis w
    have h1 : e₁'.toFun w = linComb w (fun i' => e₁'.toFun (stdBasis i')) := by
      conv_lhs => rw [hw]
      let L : LinMap K d₁' d₁ := ⟨e₁'.toFun, e₁'.map_add, e₁'.map_smul⟩
      exact linMap_linComb L w stdBasis
    change e₁'.toFun w i = _
    rw [h1]; dsimp only [linComb, B₁, e₁', repIso_symm]; exact finSum_congr (fun i' => mul_comm _ _)
  have hA₂ : ∀ v j', e₂.toFun v j' = finSum (fun j => A₂ j' j * v j) := fun v j' => by
    have hv := vec_eq_linComb_stdBasis v
    have h1 : e₂.toFun v = linComb v (fun j => e₂.toFun (stdBasis j)) := by
      conv_lhs => rw [hv]
      let L : LinMap K d₂ d₂' := ⟨e₂.toFun, e₂.map_add, e₂.map_smul⟩
      exact linMap_linComb L v stdBasis
    rw [h1]; dsimp only [linComb, A₂]; exact finSum_congr (fun j => mul_comm _ _)
  have hB₂ : ∀ w j, e₂.invFun w j = finSum (fun j' => B₂ j j' * w j') := fun w j => by
    let e₂' := repIso_symm e₂
    have hw := vec_eq_linComb_stdBasis w
    have h1 : e₂'.toFun w = linComb w (fun j' => e₂'.toFun (stdBasis j')) := by
      conv_lhs => rw [hw]
      let L : LinMap K d₂' d₂ := ⟨e₂'.toFun, e₂'.map_add, e₂'.map_smul⟩
      exact linMap_linComb L w stdBasis
    change e₂'.toFun w j = _
    rw [h1]; dsimp only [linComb, B₂, e₂', repIso_symm]; exact finSum_congr (fun j' => mul_comm _ _)
  have hBA₁ : ∀ i₁ i₂, finSum (fun i' => B₁ i₁ i' * A₁ i' i₂) = if i₁ = i₂ then 1 else 0 := fun i₁ i₂ => by
    have h := congrFun (e₁.left_inv (stdBasis i₂)) i₁
    rw [hB₁] at h
    dsimp only [A₁]; rw [h]; rfl
  have hAB₁ : ∀ i₁' i₂', finSum (fun i => A₁ i₁' i * B₁ i i₂') = if i₁' = i₂' then 1 else 0 := fun i₁' i₂' => by
    have h := congrFun (e₁.right_inv (stdBasis i₂')) i₁'
    rw [hA₁] at h
    dsimp only [B₁]; rw [h]; rfl
  have hBA₂ : ∀ j₁ j₂, finSum (fun j' => B₂ j₁ j' * A₂ j' j₂) = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ => by
    have h := congrFun (e₂.left_inv (stdBasis j₂)) j₁
    rw [hB₂] at h
    dsimp only [A₂]; rw [h]; rfl
  have hAB₂ : ∀ j₁' j₂', finSum (fun j => A₂ j₁' j * B₂ j j₂') = if j₁' = j₂' then 1 else 0 := fun j₁' j₂' => by
    have h := congrFun (e₂.right_inv (stdBasis j₂')) j₁'
    rw [hA₂] at h
    dsimp only [B₂]; rw [h]; rfl
  have hint₁ : ∀ g i' i, finSum (fun k => A₁ i' k * ρ₁.mat g k i) =
      finSum (fun k' => ρ₁'.mat g i' k' * A₁ k' i) := fun g i' i => by
    have h := congrFun (e₁.intertwine g (stdBasis i)) i'
    rw [hA₁, matVec_stdBasis] at h
    dsimp only [matVec] at h
    exact h
  have hint₂ : ∀ h j' j, finSum (fun l => A₂ j' l * ρ₂.mat h l j) =
      finSum (fun l' => ρ₂'.mat h j' l' * A₂ l' j) := fun h j' j => by
    have he := congrFun (e₂.intertwine h (stdBasis j)) j'
    rw [hA₂, matVec_stdBasis] at he
    dsimp only [matVec] at he
    exact he
  have h4mul : ∀ a b c d e : K, (a * b) * ((c * d) * e) = ((a * c) * (b * d)) * e := fun a b c d e => by
    rw [← mul_assoc (a * b), mul_mul_mul_comm]
  exact
    { toFun := fun v k' =>
        finSum (fun k : Fin (d₁ * d₂) =>
          (A₁ (finPairFst k') (finPairFst k) * A₂ (finPairSnd k') (finPairSnd k)) * v k)
      invFun := fun w k =>
        finSum (fun k' : Fin (d₁' * d₂') =>
          (B₁ (finPairFst k) (finPairFst k') * B₂ (finPairSnd k) (finPairSnd k')) * w k')
      left_inv := fun v => by
        funext k
        dsimp only
        have h1 : finSum (fun k' => (B₁ (finPairFst k) (finPairFst k') * B₂ (finPairSnd k) (finPairSnd k')) *
            finSum (fun l => (A₁ (finPairFst k') (finPairFst l) * A₂ (finPairSnd k') (finPairSnd l)) * v l)) =
            finSum (fun l => (finSum (fun k' =>
              (B₁ (finPairFst k) (finPairFst k') * A₁ (finPairFst k') (finPairFst l)) *
              (B₂ (finPairSnd k) (finPairSnd k') * A₂ (finPairSnd k') (finPairSnd l)))) * v l) := by
          conv_lhs =>
            arg 1; ext k'
            rw [← finSum_mul_left]
          rw [finSum_swap]
          apply finSum_congr; intro l
          rw [← finSum_mul_right]
          apply finSum_congr; intro k'
          exact h4mul _ _ _ _ _
        rw [h1]
        rw [finSum_single k]
        · have h2 : finSum (fun k' : Fin (d₁' * d₂') =>
              (B₁ (finPairFst k) (finPairFst k') * A₁ (finPairFst k') (finPairFst k)) *
              (B₂ (finPairSnd k) (finPairSnd k') * A₂ (finPairSnd k') (finPairSnd k))) = 1 := by
            rw [finSum_prod (f := fun i' j' =>
              (B₁ (finPairFst k) i' * A₁ i' (finPairFst k)) *
              (B₂ (finPairSnd k) j' * A₂ j' (finPairSnd k)))]
            have h3 : finSum (fun i' => finSum (fun j' =>
                (B₁ (finPairFst k) i' * A₁ i' (finPairFst k)) *
                (B₂ (finPairSnd k) j' * A₂ j' (finPairSnd k)))) =
                finSum (fun i' => (B₁ (finPairFst k) i' * A₁ i' (finPairFst k)) *
                  finSum (fun j' => B₂ (finPairSnd k) j' * A₂ j' (finPairSnd k))) :=
              finSum_congr (fun i' => finSum_mul_left _ _)
            rw [h3]
            have h4 : finSum (fun j' => B₂ (finPairSnd k) j' * A₂ j' (finPairSnd k)) = 1 := by
              rw [hBA₂, if_pos rfl]
            simp only [h4, mul_one]
            rw [hBA₁, if_pos rfl]
          rw [h2, one_mul]
        · intro l hlk
          have h2 : finSum (fun k' : Fin (d₁' * d₂') =>
              (B₁ (finPairFst k) (finPairFst k') * A₁ (finPairFst k') (finPairFst l)) *
              (B₂ (finPairSnd k) (finPairSnd k') * A₂ (finPairSnd k') (finPairSnd l))) = 0 := by
            rw [finSum_prod (f := fun i' j' =>
              (B₁ (finPairFst k) i' * A₁ i' (finPairFst l)) *
              (B₂ (finPairSnd k) j' * A₂ j' (finPairSnd l)))]
            have h3 : finSum (fun i' => finSum (fun j' =>
                (B₁ (finPairFst k) i' * A₁ i' (finPairFst l)) *
                (B₂ (finPairSnd k) j' * A₂ j' (finPairSnd l)))) =
                finSum (fun i' => (B₁ (finPairFst k) i' * A₁ i' (finPairFst l)) *
                  finSum (fun j' => B₂ (finPairSnd k) j' * A₂ j' (finPairSnd l))) :=
              finSum_congr (fun i' => finSum_mul_left _ _)
            rw [h3]
            by_cases hf : finPairFst k = finPairFst l
            · have hs : finPairSnd k ≠ finPairSnd l := fun h => hlk (Eq.symm (by
                rw [← finPairIdx_fst_snd k, ← finPairIdx_fst_snd l, hf, h]))
              have h4 : finSum (fun j' => B₂ (finPairSnd k) j' * A₂ j' (finPairSnd l)) = 0 := by
                rw [hBA₂, if_neg hs]
              simp only [h4, mul_zero]; exact finSum_zero
            · rw [finSum_mul_right, hBA₁, if_neg hf, zero_mul]
          rw [h2, zero_mul]
      right_inv := fun w => by
        funext k'
        dsimp only
        have h1 : finSum (fun k => (A₁ (finPairFst k') (finPairFst k) * A₂ (finPairSnd k') (finPairSnd k)) *
            finSum (fun l' => (B₁ (finPairFst k) (finPairFst l') * B₂ (finPairSnd k) (finPairSnd l')) * w l')) =
            finSum (fun l' => (finSum (fun k =>
              (A₁ (finPairFst k') (finPairFst k) * B₁ (finPairFst k) (finPairFst l')) *
              (A₂ (finPairSnd k') (finPairSnd k) * B₂ (finPairSnd k) (finPairSnd l')))) * w l') := by
          conv_lhs =>
            arg 1; ext k
            rw [← finSum_mul_left]
          rw [finSum_swap]
          apply finSum_congr; intro l'
          rw [← finSum_mul_right]
          apply finSum_congr; intro k
          exact h4mul _ _ _ _ _
        rw [h1]
        rw [finSum_single k']
        · have h2 : finSum (fun k : Fin (d₁ * d₂) =>
              (A₁ (finPairFst k') (finPairFst k) * B₁ (finPairFst k) (finPairFst k')) *
              (A₂ (finPairSnd k') (finPairSnd k) * B₂ (finPairSnd k) (finPairSnd k'))) = 1 := by
            rw [finSum_prod (f := fun i j =>
              (A₁ (finPairFst k') i * B₁ i (finPairFst k')) *
              (A₂ (finPairSnd k') j * B₂ j (finPairSnd k')))]
            have h3 : finSum (fun i => finSum (fun j =>
                (A₁ (finPairFst k') i * B₁ i (finPairFst k')) *
                (A₂ (finPairSnd k') j * B₂ j (finPairSnd k')))) =
                finSum (fun i => (A₁ (finPairFst k') i * B₁ i (finPairFst k')) *
                  finSum (fun j => A₂ (finPairSnd k') j * B₂ j (finPairSnd k'))) :=
              finSum_congr (fun i => finSum_mul_left _ _)
            rw [h3]
            have h4 : finSum (fun j => A₂ (finPairSnd k') j * B₂ j (finPairSnd k')) = 1 := by
              rw [hAB₂, if_pos rfl]
            simp only [h4, mul_one]
            rw [hAB₁, if_pos rfl]
          rw [h2, one_mul]
        · intro l' hlk
          have h2 : finSum (fun k : Fin (d₁ * d₂) =>
              (A₁ (finPairFst k') (finPairFst k) * B₁ (finPairFst k) (finPairFst l')) *
              (A₂ (finPairSnd k') (finPairSnd k) * B₂ (finPairSnd k) (finPairSnd l'))) = 0 := by
            rw [finSum_prod (f := fun i j =>
              (A₁ (finPairFst k') i * B₁ i (finPairFst l')) *
              (A₂ (finPairSnd k') j * B₂ j (finPairSnd l')))]
            have h3 : finSum (fun i => finSum (fun j =>
                (A₁ (finPairFst k') i * B₁ i (finPairFst l')) *
                (A₂ (finPairSnd k') j * B₂ j (finPairSnd l')))) =
                finSum (fun i => (A₁ (finPairFst k') i * B₁ i (finPairFst l')) *
                  finSum (fun j => A₂ (finPairSnd k') j * B₂ j (finPairSnd l'))) :=
              finSum_congr (fun i => finSum_mul_left _ _)
            rw [h3]
            by_cases hf : finPairFst k' = finPairFst l'
            · have hs : finPairSnd k' ≠ finPairSnd l' := fun h => hlk (Eq.symm (by
                rw [← finPairIdx_fst_snd k', ← finPairIdx_fst_snd l', hf, h]))
              have h4 : finSum (fun j => A₂ (finPairSnd k') j * B₂ j (finPairSnd l')) = 0 := by
                rw [hAB₂, if_neg hs]
              simp only [h4, mul_zero]; exact finSum_zero
            · rw [finSum_mul_right, hAB₁, if_neg hf, zero_mul]
          rw [h2, zero_mul]
      map_add := fun u v => by
        funext k'; dsimp only [vecAdd]
        rw [← finSum_add]; apply finSum_congr; intro k; exact mul_add _ _ _
      map_smul := fun c v => by
        funext k'; dsimp only [vecScale]
        rw [← finSum_mul_left]; apply finSum_congr; intro k; exact mul_left_comm _ _ _
      intertwine := fun gh v => by
        funext k'
        dsimp only [matVec, kroneckerRep]
        have hlhs : finSum (fun k => (A₁ (finPairFst k') (finPairFst k) * A₂ (finPairSnd k') (finPairSnd k)) *
            finSum (fun l => (ρ₁.mat gh.1 (finPairFst k) (finPairFst l) *
              ρ₂.mat gh.2 (finPairSnd k) (finPairSnd l)) * v l)) =
            finSum (fun l =>
              (finSum (fun a => A₁ (finPairFst k') a * ρ₁.mat gh.1 a (finPairFst l)) *
               finSum (fun b => A₂ (finPairSnd k') b * ρ₂.mat gh.2 b (finPairSnd l))) * v l) := by
          conv_lhs =>
            arg 1; ext k
            rw [← finSum_mul_left]
          rw [finSum_swap]
          apply finSum_congr; intro l
          rw [← finSum_mul_right, ← finSum_mul_right]
          rw [finSum_prod (f := fun a b =>
            (A₁ (finPairFst k') a * A₂ (finPairSnd k') b) *
            ((ρ₁.mat gh.1 a (finPairFst l) * ρ₂.mat gh.2 b (finPairSnd l)) * v l))]
          apply finSum_congr; intro a
          rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro b
          exact h4mul _ _ _ _ _
        have hrhs : finSum (fun l' => (ρ₁'.mat gh.1 (finPairFst k') (finPairFst l') *
              ρ₂'.mat gh.2 (finPairSnd k') (finPairSnd l')) *
            finSum (fun l => (A₁ (finPairFst l') (finPairFst l) * A₂ (finPairSnd l') (finPairSnd l)) * v l)) =
            finSum (fun l =>
              (finSum (fun a' => ρ₁'.mat gh.1 (finPairFst k') a' * A₁ a' (finPairFst l)) *
               finSum (fun b' => ρ₂'.mat gh.2 (finPairSnd k') b' * A₂ b' (finPairSnd l))) * v l) := by
          conv_lhs =>
            arg 1; ext l'
            rw [← finSum_mul_left]
          rw [finSum_swap]
          apply finSum_congr; intro l
          rw [← finSum_mul_right, ← finSum_mul_right]
          rw [finSum_prod (f := fun a' b' =>
            (ρ₁'.mat gh.1 (finPairFst k') a' * ρ₂'.mat gh.2 (finPairSnd k') b') *
            ((A₁ a' (finPairFst l) * A₂ b' (finPairSnd l)) * v l))]
          apply finSum_congr; intro a'
          rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro b'
          exact h4mul _ _ _ _ _
        rw [hlhs, hrhs]
        apply finSum_congr; intro l
        rw [hint₁, hint₂] }

private theorem kroneckerRep_monomial {K G H : Type} [Field K] {n m d₁ d₂ : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m}
    {ρ₁ : MatRep K grpG d₁} {ρ₂ : MatRep K grpH d₂}
    (h₁ : IsMonomial ρ₁) (h₂ : IsMonomial ρ₂) :
    IsMonomial (kroneckerRep ρ₁ ρ₂) := by
  rcases h₁ with ⟨H₁, m₁, T₁, χ₁, ρ₁', hρ₁', ⟨e₁⟩⟩
  rcases h₂ with ⟨H₂, m₂, T₂, χ₂, ρ₂', hρ₂', ⟨e₂⟩⟩
  let Hprod : Subgroup (prodGrp grpG grpH) :=
    { mem := fun gh => H₁.mem gh.1 ∧ H₂.mem gh.2
      one_mem := ⟨H₁.one_mem, H₂.one_mem⟩
      mul_mem := fun a b ha hb => ⟨H₁.mul_mem _ _ ha.1 hb.1, H₂.mul_mem _ _ ha.2 hb.2⟩
      inv_mem := fun a ha => ⟨H₁.inv_mem _ ha.1, H₂.inv_mem _ ha.2⟩ }
  let Tprod : Transversal Hprod (m₁ * m₂) :=
    { rep := fun k => (T₁.rep (finPairFst k), T₂.rep (finPairSnd k))
      idx := fun gh => finPairIdx (T₁.idx gh.1) (T₂.idx gh.2)
      sub := fun gh => (T₁.sub gh.1, T₂.sub gh.2)
      sub_mem := fun gh => ⟨T₁.sub_mem gh.1, T₂.sub_mem gh.2⟩
      decomp := fun gh => by
        dsimp only [prodGrp]
        rw [finPairFst_idx, finPairSnd_idx]
        exact Prod.ext (T₁.decomp gh.1) (T₂.decomp gh.2)
      unique := fun k h hh => by
        have h1 := T₁.unique (finPairFst k) h.1 hh.1
        have h2 := T₂.unique (finPairSnd k) h.2 hh.2
        constructor
        · dsimp only [prodGrp]; rw [h1.1, h2.1, finPairIdx_fst_snd]
        · exact Prod.ext h1.2 h2.2 }
  let χprod : LinearChar K Hprod :=
    { val := fun gh => χ₁.val gh.1 * χ₂.val gh.2
      val_one := by dsimp only [prodGrp]; rw [χ₁.val_one, χ₂.val_one, mul_one]
      val_mul := fun a b ha hb => by
        dsimp only [prodGrp]; rw [χ₁.val_mul _ _ ha.1 hb.1, χ₂.val_mul _ _ ha.2 hb.2]
        exact mul_mul_mul_comm _ _ _ _ }
  have hmat_eq : ∀ gh, (kroneckerRep ρ₁' ρ₂').mat gh = indMat Hprod Tprod χprod gh := by
    intro gh
    funext i j
    dsimp only [kroneckerRep, indMat, Tprod, χprod, prodGrp]
    rw [hρ₁', hρ₂']
    dsimp only [indMat]
    by_cases h1 : T₁.idx (grpG.mul gh.1 (T₁.rep (finPairFst j))) = finPairFst i
    · by_cases h2 : T₂.idx (grpH.mul gh.2 (T₂.rep (finPairSnd j))) = finPairSnd i
      · have hpair : finPairIdx (T₁.idx (grpG.mul gh.1 (T₁.rep (finPairFst j))))
            (T₂.idx (grpH.mul gh.2 (T₂.rep (finPairSnd j)))) = i := by
          rw [h1, h2, finPairIdx_fst_snd]
        rw [if_pos h1, if_pos h2, if_pos hpair]
      · have hpair : finPairIdx (T₁.idx (grpG.mul gh.1 (T₁.rep (finPairFst j))))
            (T₂.idx (grpH.mul gh.2 (T₂.rep (finPairSnd j)))) ≠ i := fun h => h2 (by
          have := congrArg finPairSnd h; rw [finPairSnd_idx] at this; exact this)
        rw [if_pos h1, if_neg h2, if_neg hpair, mul_zero]
    · have hpair : finPairIdx (T₁.idx (grpG.mul gh.1 (T₁.rep (finPairFst j))))
          (T₂.idx (grpH.mul gh.2 (T₂.rep (finPairSnd j)))) ≠ i := fun h => h1 (by
        have := congrArg finPairFst h; rw [finPairFst_idx] at this; exact this)
      rw [if_neg h1, if_neg hpair, zero_mul]
  exact ⟨Hprod, m₁ * m₂, Tprod, χprod, kroneckerRep ρ₁' ρ₂', hmat_eq, ⟨kroneckerRep_iso e₁ e₂⟩⟩

private theorem intertwiners_linIndep {K G : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n d₁ d : Nat} {grp : FinGrp G n}
    (θ : MatRep K grp d₁) (ρ : MatRep K grp d) (hθ : IsIrred θ)
    {k : Nat} (Fs : Fin k → LinMap K d₁ d)
    (hint : ∀ q g v, (Fs q).toFun (matVec (θ.mat g) v) = matVec (ρ.mat g) ((Fs q).toFun v))
    (hind : ∀ cs : Fin k → K, (∀ v : Vec K d₁, linComb cs (fun q => (Fs q).toFun v) = vecZero) →
      ∀ q, cs q = 0) :
    ∀ us : Fin k → Vec K d₁,
      (fun i => finSum (fun q => (Fs q).toFun (us q) i)) = vecZero →
      ∀ q, us q = vecZero := by
  induction k with
  | zero => intro _ _ q; exact Fin.elim0 q
  | succ k ih =>
    intro us hsum
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let initF : Fin k → LinMap K d₁ d := fun q => Fs ⟨q.1, Nat.lt_succ_of_lt q.2⟩
    have hinit_int : ∀ q g v, (initF q).toFun (matVec (θ.mat g) v) = matVec (ρ.mat g) ((initF q).toFun v) :=
      fun q => hint ⟨q.1, Nat.lt_succ_of_lt q.2⟩
    have hinit_ind : ∀ cs : Fin k → K, (∀ v : Vec K d₁, linComb cs (fun q => (initF q).toFun v) = vecZero) →
        ∀ q, cs q = 0 := by
      intro cs hcs q
      let cs' : Fin (k + 1) → K := fun j => if h : j.1 < k then cs ⟨j.1, h⟩ else 0
      have h0 : ∀ v, linComb cs' (fun j => (Fs j).toFun v) = vecZero := fun v => by
        funext i
        dsimp only [linComb]
        rw [finSum_snoc]
        have hlast0 : cs' last = 0 := by dsimp only [cs', last]; rw [dif_neg (Nat.lt_irrefl k)]
        rw [hlast0, zero_mul, add_zero]
        have hpre : finSum (fun j : Fin k => cs' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * (Fs ⟨j.1, Nat.lt_succ_of_lt j.2⟩).toFun v i) =
            linComb cs (fun q => (initF q).toFun v) i := by
          dsimp only [linComb]; apply finSum_congr; intro j
          dsimp only [cs', initF]; rw [dif_pos j.2]
        rw [hpre, hcs v]
      have hq := hind cs' h0 ⟨q.1, Nat.lt_succ_of_lt q.2⟩
      dsimp only [cs'] at hq; rw [dif_pos q.2] at hq; exact hq
    have ih' := ih initF hinit_int hinit_ind
    have hlast_zero : us last = vecZero := by
      by_contra hne
      let K_sub : VecSubspace K d₁ :=
        { mem := fun u => ∃ vs : Fin k → Vec K d₁,
            (fun i => (Fs last).toFun u i + finSum (fun q => (initF q).toFun (vs q) i)) = vecZero
          zero_mem := ⟨fun _ => vecZero, by
            funext i; rw [linMap_zero]; dsimp only [vecZero]
            have h0 : finSum (fun q => (initF q).toFun vecZero i) = 0 := by
              rw [finSum_congr (fun q => by rw [linMap_zero])]; exact finSum_zero
            rw [h0, add_zero]⟩
          add_mem := fun u₁ u₂ ⟨vs₁, h₁⟩ ⟨vs₂, h₂⟩ =>
            ⟨fun q => vecAdd (vs₁ q) (vs₂ q), by
              funext i
              have ha := congrFun h₁ i
              have hb := congrFun h₂ i
              dsimp only [vecZero] at ha hb ⊢
              rw [(Fs last).map_add]
              dsimp only [vecAdd]
              have hsum_add : finSum (fun q => (initF q).toFun (vecAdd (vs₁ q) (vs₂ q)) i) =
                  finSum (fun q => (initF q).toFun (vs₁ q) i) + finSum (fun q => (initF q).toFun (vs₂ q) i) := by
                rw [← finSum_add]; apply finSum_congr; intro q; rw [(initF q).map_add]; rfl
              rw [hsum_add, add_add_add_comm, ha, hb, add_zero]⟩
          smul_mem := fun c u ⟨vs, hv⟩ =>
            ⟨fun q => vecScale c (vs q), by
              funext i
              have ha := congrFun hv i
              dsimp only [vecZero] at ha ⊢
              rw [(Fs last).map_smul]; dsimp only [vecScale]
              have hsm : finSum (fun q => (initF q).toFun (vecScale c (vs q)) i) =
                  c * finSum (fun q => (initF q).toFun (vs q) i) := by
                rw [← finSum_mul_left]; apply finSum_congr; intro q; rw [(initF q).map_smul]; rfl
              rw [hsm, ← mul_add, ha, mul_zero]⟩ }
      have hK_inv : IsGInvSubspace θ K_sub := fun g u ⟨vs, hv⟩ =>
        ⟨fun q => matVec (θ.mat g) (vs q), by
          have h1 : (fun i => (Fs last).toFun (matVec (θ.mat g) u) i +
              finSum (fun q => (initF q).toFun (matVec (θ.mat g) (vs q)) i)) =
              matVec (ρ.mat g) (fun i => (Fs last).toFun u i + finSum (fun q => (initF q).toFun (vs q) i)) := by
            funext i
            rw [hint last g u]
            dsimp only [matVec]
            have h2 : finSum (fun j => ρ.mat g i j * ((Fs last).toFun u j + finSum (fun q => (initF q).toFun (vs q) j))) =
                finSum (fun j => ρ.mat g i j * (Fs last).toFun u j) +
                finSum (fun j => ρ.mat g i j * finSum (fun q => (initF q).toFun (vs q) j)) := by
              rw [← finSum_add]; apply finSum_congr; intro j; exact mul_add _ _ _
            rw [h2]; congr 1
            conv_rhs =>
              arg 1; ext j
              rw [← finSum_mul_left]
            rw [finSum_swap]
            apply finSum_congr; intro q
            rw [hinit_int q g (vs q)]; rfl
          rw [h1, hv, matVec_zero]⟩
      have hu_mem : K_sub.mem (us last) := ⟨fun q => us ⟨q.1, Nat.lt_succ_of_lt q.2⟩, by
        funext i
        have hi := congrFun hsum i
        dsimp only [vecZero] at hi ⊢
        rw [finSum_snoc] at hi
        rw [add_comm]; exact hi⟩
      rcases hθ.2 K_sub hK_inv with h0 | htop
      · exact hne (h0 _ hu_mem)
      · let chosenVs : Vec K d₁ → Fin k → Vec K d₁ := fun u => Classical.choose (htop u)
        have hchosen : ∀ u, (fun i => (Fs last).toFun u i +
            finSum (fun q => (initF q).toFun (chosenVs u q) i)) = vecZero :=
          fun u => Classical.choose_spec (htop u)
        have huniq : ∀ (u : Vec K d₁) (vs : Fin k → Vec K d₁),
            (fun i => (Fs last).toFun u i + finSum (fun q => (initF q).toFun (vs q) i)) = vecZero →
            ∀ q, vs q = chosenVs u q := by
          intro u vs hvs q
          have hdiff : (fun i => finSum (fun r => (initF r).toFun (vecSub (vs r) (chosenVs u r)) i)) = vecZero := by
            funext i
            have ha := congrFun hvs i
            have hb := congrFun (hchosen u) i
            dsimp only [vecZero] at ha hb ⊢
            have hsub : finSum (fun r => (initF r).toFun (vecSub (vs r) (chosenVs u r)) i) =
                finSum (fun r => (initF r).toFun (vs r) i) - finSum (fun r => (initF r).toFun (chosenVs u r) i) := by
              have : finSum (fun r => (initF r).toFun (vecSub (vs r) (chosenVs u r)) i) +
                  finSum (fun r => (initF r).toFun (chosenVs u r) i) =
                  finSum (fun r => (initF r).toFun (vs r) i) := by
                rw [← finSum_add]; apply finSum_congr; intro r
                rw [linMap_sub]; dsimp only [vecSub]; exact sub_add_cancel _ _
              exact eq_sub_of_add_eq this
            rw [hsub]
            have h1 : finSum (fun r => (initF r).toFun (vs r) i) = -((Fs last).toFun u i) :=
              eq_neg_of_add_eq_zero_right ha
            have h2 : finSum (fun r => (initF r).toFun (chosenVs u r) i) = -((Fs last).toFun u i) :=
              eq_neg_of_add_eq_zero_right hb
            rw [h1, h2, sub_self]
          have hz := ih' (fun r => vecSub (vs r) (chosenVs u r)) hdiff q
          exact (vecSub_eq_zero_iff (vs q) (chosenVs u q)).mp hz
        have hscalar : ∀ q : Fin k, ∃ c : K, ∀ u : Vec K d₁, chosenVs u q = vecScale c u := by
          intro q
          let φ : LinMap K d₁ d₁ :=
            { toFun := fun u => chosenVs u q
              map_add := fun u₁ u₂ => (huniq (vecAdd u₁ u₂) (fun r => vecAdd (chosenVs u₁ r) (chosenVs u₂ r)) (by
                funext i
                have ha := congrFun (hchosen u₁) i
                have hb := congrFun (hchosen u₂) i
                dsimp only [vecZero] at ha hb ⊢
                rw [(Fs last).map_add]; dsimp only [vecAdd]
                have hadd : finSum (fun r => (initF r).toFun (vecAdd (chosenVs u₁ r) (chosenVs u₂ r)) i) =
                    finSum (fun r => (initF r).toFun (chosenVs u₁ r) i) +
                    finSum (fun r => (initF r).toFun (chosenVs u₂ r) i) := by
                  rw [← finSum_add]; apply finSum_congr; intro r; rw [(initF r).map_add]; rfl
                rw [hadd, add_add_add_comm, ha, hb, add_zero]) q).symm
              map_smul := fun c u => (huniq (vecScale c u) (fun r => vecScale c (chosenVs u r)) (by
                funext i
                have ha := congrFun (hchosen u) i
                dsimp only [vecZero] at ha ⊢
                rw [(Fs last).map_smul]; dsimp only [vecScale]
                have hsm : finSum (fun r => (initF r).toFun (vecScale c (chosenVs u r)) i) =
                    c * finSum (fun r => (initF r).toFun (chosenVs u r) i) := by
                  rw [← finSum_mul_left]; apply finSum_congr; intro r; rw [(initF r).map_smul]; rfl
                rw [hsm, ← mul_add, ha, mul_zero]) q).symm }
          have hφ_int : ∀ g u, φ.toFun (matVec (θ.mat g) u) = matVec (θ.mat g) (φ.toFun u) := fun g u =>
            (huniq (matVec (θ.mat g) u) (fun r => matVec (θ.mat g) (chosenVs u r)) (by
              have h1 : (fun i => (Fs last).toFun (matVec (θ.mat g) u) i +
                  finSum (fun r => (initF r).toFun (matVec (θ.mat g) (chosenVs u r)) i)) =
                  matVec (ρ.mat g) (fun i => (Fs last).toFun u i +
                    finSum (fun r => (initF r).toFun (chosenVs u r) i)) := by
                funext i
                rw [hint last g u]; dsimp only [matVec]
                have h2 : finSum (fun j => ρ.mat g i j * ((Fs last).toFun u j +
                      finSum (fun r => (initF r).toFun (chosenVs u r) j))) =
                    finSum (fun j => ρ.mat g i j * (Fs last).toFun u j) +
                    finSum (fun j => ρ.mat g i j * finSum (fun r => (initF r).toFun (chosenVs u r) j)) := by
                  rw [← finSum_add]; apply finSum_congr; intro j; exact mul_add _ _ _
                rw [h2]; congr 1
                conv_rhs => arg 1; ext j; rw [← finSum_mul_left]
                rw [finSum_swap]; apply finSum_congr; intro r
                rw [hinit_int r g (chosenVs u r)]; rfl
              rw [h1, hchosen u, matVec_zero]) q).symm
          let Aφ : Mat K d₁ := fun i j => φ.toFun (stdBasis j) i
          have hAφ : ∀ u, matVec Aφ u = φ.toFun u := fun u => by
            have hu := vec_eq_linComb_stdBasis u
            have h1 : φ.toFun u = linComb u (fun j => φ.toFun (stdBasis j)) := by
              conv_lhs => rw [hu]; exact linMap_linComb φ u stdBasis
            rw [h1]; funext i; dsimp only [matVec, linComb, Aφ]; exact finSum_congr (fun j => mul_comm _ _)
          have hAφ_comm : ∀ g, matMul Aφ (θ.mat g) = matMul (θ.mat g) Aφ := fun g =>
            mat_eq_of_matVec_eq (fun u => by rw [matVec_mul, matVec_mul, hAφ, hAφ, hφ_int])
          rcases schur_end hK hθ Aφ hAφ_comm with ⟨lam, hlam⟩
          exact ⟨lam, fun u => by change φ.toFun u = vecScale lam u; rw [← hAφ u, hlam u]⟩
        let cs : Fin (k + 1) → K := fun j =>
          if h : j.1 < k then Classical.choose (hscalar ⟨j.1, h⟩) else 1
        have hlin0 : ∀ u, linComb cs (fun j => (Fs j).toFun u) = vecZero := fun u => by
          funext i
          dsimp only [linComb, vecZero]
          rw [finSum_snoc]
          have hclast : cs last = 1 := by dsimp only [cs, last]; rw [dif_neg (Nat.lt_irrefl k)]
          rw [hclast, one_mul]
          have hpre : finSum (fun q : Fin k => cs ⟨q.1, Nat.lt_succ_of_lt q.2⟩ * (Fs ⟨q.1, Nat.lt_succ_of_lt q.2⟩).toFun u i) =
              finSum (fun q : Fin k => (initF q).toFun (chosenVs u q) i) := by
            apply finSum_congr; intro q
            dsimp only [cs, initF]
            rw [dif_pos q.2, Classical.choose_spec (hscalar q) u, (Fs ⟨q.1, Nat.lt_succ_of_lt q.2⟩).map_smul]; rfl
          rw [hpre, add_comm]
          exact congrFun (hchosen u) i
        have h10 := hind cs hlin0 last
        dsimp only [cs, last] at h10
        rw [dif_neg (Nat.lt_irrefl k)] at h10
        exact one_ne_zero h10
    intro q
    by_cases hq : q.1 < k
    · have hsum' : (fun i => finSum (fun r : Fin k => (initF r).toFun (us ⟨r.1, Nat.lt_succ_of_lt r.2⟩) i)) = vecZero := by
        funext i
        have hi := congrFun hsum i
        rw [finSum_snoc, hlast_zero, linMap_zero] at hi
        dsimp only [vecZero] at hi ⊢
        rw [add_zero] at hi
        exact hi
      exact ih' (fun r => us ⟨r.1, Nat.lt_succ_of_lt r.2⟩) hsum' ⟨q.1, hq⟩
    · have hq_eq : q = last := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp q.2) (Nat.not_lt.mp hq))
      rw [hq_eq]; exact hlast_zero

private theorem irred_prod_decomp {K G H : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n m d : Nat} (grpG : FinGrp G n) (grpH : FinGrp H m)
    (ρ : MatRep K (prodGrp grpG grpH) d) (hirr : IsIrred ρ) :
    ∃ (d₁ d₂ : Nat) (θ₁ : MatRep K grpG d₁) (θ₂ : MatRep K grpH d₂),
      IsIrred θ₁ ∧ IsIrred θ₂ ∧ Nonempty (RepIso (kroneckerRep θ₁ θ₂) ρ) := by
  let ρG : MatRep K grpG d :=
    { mat := fun g => ρ.mat (g, grpH.one)
      map_one := ρ.map_one
      map_mul := fun g₁ g₂ => by
        have h : (grpG.mul g₁ g₂, grpH.one) = (prodGrp grpG grpH).mul (g₁, grpH.one) (g₂, grpH.one) :=
          Prod.ext rfl (grpH.mul_one grpH.one).symm
        rw [h, ρ.map_mul] }
  rcases exists_irred_subrep ρG hirr.1 with ⟨d₁, θ₁, ι₀, hθ₁_irr, hι₀_inj, hι₀_int⟩
  have hd₁_pos : 1 ≤ d₁ := hθ₁_irr.1
  let mapOfVec : Vec K (d * d₁) → LinMap K d₁ d := fun u =>
    { toFun := fun x i => finSum (fun j => u (finPairIdx i j) * x j)
      map_add := fun x y => by
        funext i; dsimp only [vecAdd]; rw [← finSum_add]; apply finSum_congr; intro j; exact mul_add _ _ _
      map_smul := fun c x => by
        funext i; dsimp only [vecScale]; rw [← finSum_mul_left]; apply finSum_congr; intro j; exact mul_left_comm _ _ _ }
  let E : VecSubspace K (d * d₁) :=
    { mem := fun u => ∀ (g : G) (x : Vec K d₁),
        (mapOfVec u).toFun (matVec (θ₁.mat g) x) = matVec (ρG.mat g) ((mapOfVec u).toFun x)
      zero_mem := fun g x => by
        have h0 : ∀ y, (mapOfVec vecZero).toFun y = vecZero := fun y => by
          funext a; dsimp only [mapOfVec, vecZero]
          rw [finSum_congr (fun j => zero_mul (y j))]; exact finSum_zero
        rw [h0, h0, matVec_zero]
      add_mem := fun u v hu hv g x => by
        have hadd : ∀ y, (mapOfVec (vecAdd u v)).toFun y = vecAdd ((mapOfVec u).toFun y) ((mapOfVec v).toFun y) :=
          fun y => by
            funext i; dsimp only [mapOfVec, vecAdd]
            rw [← finSum_add]; apply finSum_congr; intro j; exact add_mul _ _ _
        rw [hadd, hadd, hu g x, hv g x, matVec_add]
      smul_mem := fun c u hu g x => by
        have hsm : ∀ y, (mapOfVec (vecScale c u)).toFun y = vecScale c ((mapOfVec u).toFun y) :=
          fun y => by
            funext i; dsimp only [mapOfVec, vecScale]
            rw [← finSum_mul_left]; apply finSum_congr; intro j; exact mul_assoc _ _ _
        rw [hsm, hsm, hu g x, matVec_smul] }
  let u₀ : Vec K (d * d₁) := fun k => ι₀.toFun (stdBasis (finPairSnd k)) (finPairFst k)
  have hu₀_map : ∀ x, (mapOfVec u₀).toFun x = ι₀.toFun x := fun x => by
    have hx := vec_eq_linComb_stdBasis x
    have h1 : ι₀.toFun x = linComb x (fun j => ι₀.toFun (stdBasis j)) := by
      conv_lhs => rw [hx]; exact linMap_linComb ι₀ x stdBasis
    rw [h1]; funext i; dsimp only [mapOfVec, u₀, linComb]
    apply finSum_congr; intro j; rw [finPairFst_idx, finPairSnd_idx, mul_comm]
  have hu₀_mem : E.mem u₀ := fun g x => by
    rw [hu₀_map, hu₀_map, hι₀_int g x]
  have hu₀_ne : u₀ ≠ vecZero := by
    intro h0
    have h1 : ι₀.toFun (stdBasis ⟨0, hd₁_pos⟩) = vecZero := by
      funext i
      have hi := congrFun h0 (finPairIdx i ⟨0, hd₁_pos⟩)
      dsimp only [u₀, vecZero] at hi
      rw [finPairFst_idx, finPairSnd_idx] at hi; exact hi
    rw [← linMap_zero ι₀] at h1
    have h2 := congrFun (hι₀_inj h1) ⟨0, hd₁_pos⟩
    dsimp only [stdBasis, vecZero] at h2; rw [if_pos rfl] at h2; exact one_ne_zero h2
  let actH : H → Mat K (d * d₁) := fun h k₁ k₂ =>
    if finPairSnd k₁ = finPairSnd k₂ then ρ.mat (grpG.one, h) (finPairFst k₁) (finPairFst k₂) else 0
  have hactH_map : ∀ h u x, (mapOfVec (matVec (actH h) u)).toFun x =
      matVec (ρ.mat (grpG.one, h)) ((mapOfVec u).toFun x) := fun h u x => by
    funext i
    dsimp only [mapOfVec, matVec, actH]
    conv_rhs => arg 1; ext a; rw [← finSum_mul_left]
    rw [finSum_swap]
    apply finSum_congr; intro j
    rw [← finSum_mul_right, finSum_prod_fn, finSum_swap, finSum_single j]
    · apply finSum_congr; intro a
      rw [finPairFst_idx, finPairSnd_idx, finPairFst_idx, finPairSnd_idx, if_pos rfl, mul_assoc]
    · intro j' hj'
      rw [finSum_congr (fun a => by rw [finPairSnd_idx, finPairSnd_idx, if_neg hj'.symm, zero_mul, zero_mul])]
      exact finSum_zero
  let ρH_full : MatRep K grpH (d * d₁) :=
    { mat := actH
      map_one := by
        funext k₁ k₂; dsimp only [actH, matId]
        have hone : ρ.mat (grpG.one, grpH.one) = matId d := ρ.map_one
        rw [hone]; dsimp only [matId]
        by_cases h : k₁ = k₂
        · subst h; rw [if_pos rfl, if_pos rfl, if_pos rfl]
        · rw [if_neg h]
          by_cases hs : finPairSnd k₁ = finPairSnd k₂
          · have hf : finPairFst k₁ ≠ finPairFst k₂ := fun h' => h (by
              rw [← finPairIdx_fst_snd k₁, ← finPairIdx_fst_snd k₂, h', hs])
            rw [if_pos hs, if_neg hf]
          · rw [if_neg hs]
      map_mul := fun h₁ h₂ => by
        apply mat_eq_of_matVec_eq; intro u
        have hmap_inj : ∀ u₁ u₂, (∀ x, (mapOfVec u₁).toFun x = (mapOfVec u₂).toFun x) → u₁ = u₂ := by
          intro u₁ u₂ heq
          funext k
          have h := congrFun (heq (stdBasis (finPairSnd k))) (finPairFst k)
          dsimp only [mapOfVec] at h
          rw [finSum_single (finPairSnd k), finSum_single (finPairSnd k)] at h
          · dsimp only [stdBasis] at h; rw [if_pos rfl, mul_one, mul_one, finPairIdx_fst_snd] at h; exact h
          · intro j hj; dsimp only [stdBasis]; rw [if_neg hj, mul_zero]
          · intro j hj; dsimp only [stdBasis]; rw [if_neg hj, mul_zero]
        apply hmap_inj; intro x
        rw [matVec_mul, hactH_map, hactH_map, hactH_map, ← matVec_mul, ← ρ.map_mul]
        have hmul : (grpG.one, grpH.mul h₁ h₂) = (prodGrp grpG grpH).mul (grpG.one, h₁) (grpG.one, h₂) :=
          Prod.ext (grpG.mul_one grpG.one).symm rfl
        rw [hmul] }
  have hE_inv : IsGInvSubspace ρH_full E := fun h u hu g x => by
    change (mapOfVec (matVec (actH h) u)).toFun (matVec (θ₁.mat g) x) = _
    rw [hactH_map, hactH_map, hu g x, ← matVec_mul, ← matVec_mul, ← ρ.map_mul, ← ρ.map_mul]
    have hcomm : (prodGrp grpG grpH).mul (grpG.one, h) (g, grpH.one) =
        (prodGrp grpG grpH).mul (g, grpH.one) (grpG.one, h) := by
      dsimp only [prodGrp]; exact Prod.ext (by rw [grpG.one_mul, grpG.mul_one]) (by rw [grpH.mul_one, grpH.one_mul])
    rw [hcomm]
  rcases exists_basis E with ⟨mE, es, _, hes_ind, hes_span⟩
  have hmE_pos : 1 ≤ mE := by
    by_contra h0
    have hm0 : mE = 0 := by omega
    subst hm0
    rcases (hes_span u₀).mp hu₀_mem with ⟨cs, hcs⟩
    apply hu₀_ne; rw [← hcs]; funext i; rfl
  rcases subRep_of_basis ρH_full E hE_inv es hes_ind hes_span with ⟨ρE, hρE_act⟩
  rcases exists_irred_subrep ρE hmE_pos with ⟨d₂, θ₂, ι₂, hθ₂_irr, hι₂_inj, hι₂_int⟩
  have hd₂_pos : 1 ≤ d₂ := hθ₂_irr.1
  let ws : Fin d₂ → Vec K mE := fun q => ι₂.toFun (stdBasis q)
  have hws_ind : LinIndep ws := fun cs hcs q => by
    have h1 : ι₂.toFun cs = vecZero := by
      have hcs' := vec_eq_linComb_stdBasis cs
      conv_lhs => rw [hcs']
      rw [linMap_linComb ι₂ cs stdBasis]; exact hcs
    rw [← linMap_zero ι₂] at h1
    exact congrFun (hι₂_inj h1) q
  let usE : Fin d₂ → Vec K (d * d₁) := fun q => linComb (ws q) es
  let Fs : Fin d₂ → LinMap K d₁ d := fun q => mapOfVec (usE q)
  have husE_mem : ∀ q, E.mem (usE q) := fun q => (hes_span (usE q)).mpr ⟨ws q, rfl⟩
  have hFs_int : ∀ q g x, (Fs q).toFun (matVec (θ₁.mat g) x) = matVec (ρG.mat g) ((Fs q).toFun x) :=
    fun q => husE_mem q
  have hFs_ind : ∀ cs : Fin d₂ → K, (∀ x, linComb cs (fun q => (Fs q).toFun x) = vecZero) → ∀ q, cs q = 0 := by
    intro cs hcs q
    have hu_zero : linComb cs usE = vecZero := by
      funext k
      have h := congrFun (hcs (stdBasis (finPairSnd k))) (finPairFst k)
      dsimp only [linComb, Fs, mapOfVec, vecZero] at h ⊢
      have h1 : finSum (fun q => cs q * finSum (fun j => usE q (finPairIdx (finPairFst k) j) * stdBasis (finPairSnd k) j)) =
          finSum (fun q => cs q * usE q k) := by
        apply finSum_congr; intro r
        rw [finSum_single (finPairSnd k)]
        · dsimp only [stdBasis]; rw [if_pos rfl, mul_one, finPairIdx_fst_snd]
        · intro j hj; dsimp only [stdBasis]; rw [if_neg hj, mul_zero]
      rw [← h1]; exact h
    have hws_zero : linComb cs ws = vecZero := by
      have h1 : linComb (linComb cs ws) es = vecZero := by
        rw [← hu_zero]; exact (linComb_comp cs ws es).symm
      funext j; exact hes_ind (linComb cs ws) h1 j
    exact hws_ind cs hws_zero q
  let ev : LinMap K (d₁ * d₂) d :=
    { toFun := fun w i => finSum (fun q : Fin d₂ => (Fs q).toFun (fun p => w (finPairIdx p q)) i)
      map_add := fun w₁ w₂ => by
        funext i; dsimp only [vecAdd]
        rw [← finSum_add]; apply finSum_congr; intro q
        have h : (fun p => w₁ (finPairIdx p q) + w₂ (finPairIdx p q)) =
            vecAdd (fun p => w₁ (finPairIdx p q)) (fun p => w₂ (finPairIdx p q)) := rfl
        rw [h, (Fs q).map_add]; rfl
      map_smul := fun c w => by
        funext i; dsimp only [vecScale]
        rw [← finSum_mul_left]; apply finSum_congr; intro q
        have h : (fun p => c * w (finPairIdx p q)) = vecScale c (fun p => w (finPairIdx p q)) := rfl
        rw [h, (Fs q).map_smul]; rfl }
  have hev_inj : Function.Injective ev.toFun := by
    intro w₁ w₂ h
    have hdiff : ev.toFun (vecSub w₁ w₂) = vecZero := by
      rw [linMap_sub, h, vecSub_self]
    have h0 := intertwiners_linIndep hK θ₁ ρG hθ₁_irr Fs hFs_int hFs_ind
      (fun q p => vecSub w₁ w₂ (finPairIdx p q)) hdiff
    apply (vecSub_eq_zero_iff w₁ w₂).mp
    funext k
    have hk := congrFun (h0 (finPairSnd k)) (finPairFst k)
    rw [finPairIdx_fst_snd] at hk; exact hk
  have hFs_H : ∀ h q x, matVec (ρ.mat (grpG.one, h)) ((Fs q).toFun x) =
      linComb (fun r => θ₂.mat h r q) (fun r => (Fs r).toFun x) := by
    intro h q x
    have hact1 : matVec (actH h) (usE q) = linComb (fun r => θ₂.mat h r q) usE := by
      have h1 : matVec (ρH_full.mat h) (linComb (ws q) es) = linComb (matVec (ρE.mat h) (ws q)) es :=
        (hρE_act h (ws q)).symm
      have h2 : matVec (ρE.mat h) (ws q) = linComb (fun r => θ₂.mat h r q) ws := by
        dsimp only [ws]
        rw [← hι₂_int h (stdBasis q), matVec_stdBasis]
        have hv := vec_eq_linComb_stdBasis (fun r => θ₂.mat h r q)
        conv_lhs => rw [hv]
        exact linMap_linComb ι₂ (fun r => θ₂.mat h r q) stdBasis
      change matVec (ρH_full.mat h) (linComb (ws q) es) = linComb (fun r => θ₂.mat h r q) (fun r => linComb (ws r) es)
      rw [h1, h2, linComb_comp]; rfl
    rw [← hactH_map, hact1]
    funext i; dsimp only [mapOfVec, linComb, Fs]
    conv_lhs =>
      arg 1; ext j
      rw [← finSum_mul_right]
    rw [finSum_swap]
    apply finSum_congr; intro r
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    exact mul_assoc _ _ _
  have hev_int : ∀ gh w, ev.toFun (matVec ((kroneckerRep θ₁ θ₂).mat gh) w) = matVec (ρ.mat gh) (ev.toFun w) := by
    intro gh w
    have hsplit_gh : gh = (prodGrp grpG grpH).mul (grpG.one, gh.2) (gh.1, grpH.one) := by
      dsimp only [prodGrp]; exact Prod.ext (grpG.one_mul gh.1).symm (grpH.mul_one gh.2).symm
    have h1 : ∀ w, ev.toFun (matVec ((kroneckerRep θ₁ θ₂).mat (gh.1, grpH.one)) w) =
        matVec (ρG.mat gh.1) (ev.toFun w) := fun w => by
      funext i
      dsimp only [ev, matVec, kroneckerRep]
      rw [θ₂.map_one]
      have hlhs : finSum (fun q => (Fs q).toFun (fun p =>
          finSum (fun k => (θ₁.mat gh.1 (finPairFst (finPairIdx p q)) (finPairFst k) *
            matId d₂ (finPairSnd (finPairIdx p q)) (finPairSnd k)) * w k)) i) =
          finSum (fun q => (Fs q).toFun (matVec (θ₁.mat gh.1) (fun p => w (finPairIdx p q))) i) := by
        apply finSum_congr; intro q
        congr 1; funext p; dsimp only [matVec]
        rw [finSum_prod_fn, finSum_swap, finSum_single q]
        · apply finSum_congr; intro a
          rw [finPairFst_idx, finPairFst_idx, finPairSnd_idx, finPairSnd_idx]
          dsimp only [matId]; rw [if_pos rfl, mul_one]
        · intro q' hq'
          have h0 : (fun a => (θ₁.mat gh.1 (finPairFst (finPairIdx p q)) (finPairFst (finPairIdx a q')) *
              matId d₂ (finPairSnd (finPairIdx p q)) (finPairSnd (finPairIdx a q'))) * w (finPairIdx a q')) =
              (fun _ => 0) := by
            funext a; rw [finPairSnd_idx, finPairSnd_idx]; dsimp only [matId]; rw [if_neg hq'.symm, mul_zero, zero_mul]
          rw [h0]; exact finSum_zero
      rw [hlhs]
      have h2 : finSum (fun q => (Fs q).toFun (matVec (θ₁.mat gh.1) (fun p => w (finPairIdx p q))) i) =
          finSum (fun q => matVec (ρG.mat gh.1) ((Fs q).toFun (fun p => w (finPairIdx p q))) i) :=
        finSum_congr (fun q => congrFun (hFs_int q gh.1 _) i)
      rw [h2]; dsimp only [matVec]
      conv_rhs => arg 1; ext j; rw [← finSum_mul_left]
      rw [finSum_swap]
    have h2 : ∀ w, ev.toFun (matVec ((kroneckerRep θ₁ θ₂).mat (grpG.one, gh.2)) w) =
        matVec (ρ.mat (grpG.one, gh.2)) (ev.toFun w) := fun w => by
      funext i
      dsimp only [ev, matVec, kroneckerRep]
      rw [θ₁.map_one]
      have hlhs : finSum (fun r => (Fs r).toFun (fun p =>
          finSum (fun k => (matId d₁ (finPairFst (finPairIdx p r)) (finPairFst k) *
            θ₂.mat gh.2 (finPairSnd (finPairIdx p r)) (finPairSnd k)) * w k)) i) =
          finSum (fun q => linComb (fun r => θ₂.mat gh.2 r q) (fun r => (Fs r).toFun (fun p => w (finPairIdx p q))) i) := by
        have hstep : ∀ r, (fun p => finSum (fun k => (matId d₁ (finPairFst (finPairIdx p r)) (finPairFst k) *
            θ₂.mat gh.2 (finPairSnd (finPairIdx p r)) (finPairSnd k)) * w k)) =
            linComb (fun q => θ₂.mat gh.2 r q) (fun q => fun p => w (finPairIdx p q)) := fun r => by
          funext p; dsimp only [linComb]
          rw [finSum_prod_fn, finSum_single p]
          · apply finSum_congr; intro q
            rw [finPairFst_idx, finPairFst_idx, finPairSnd_idx, finPairSnd_idx]
            dsimp only [matId]; rw [if_pos rfl, one_mul]
          · intro p' hp'
            have h0 : (fun q => (matId d₁ (finPairFst (finPairIdx p r)) (finPairFst (finPairIdx p' q)) *
                θ₂.mat gh.2 (finPairSnd (finPairIdx p r)) (finPairSnd (finPairIdx p' q))) * w (finPairIdx p' q)) =
                (fun _ => 0) := by
              funext q; rw [finPairFst_idx, finPairFst_idx]; dsimp only [matId]; rw [if_neg hp'.symm, zero_mul, zero_mul]
            rw [h0]; exact finSum_zero
        have hstep2 : finSum (fun r => (Fs r).toFun (fun p =>
            finSum (fun k => (matId d₁ (finPairFst (finPairIdx p r)) (finPairFst k) *
              θ₂.mat gh.2 (finPairSnd (finPairIdx p r)) (finPairSnd k)) * w k)) i) =
            finSum (fun r => finSum (fun q => θ₂.mat gh.2 r q * (Fs r).toFun (fun p => w (finPairIdx p q)) i)) := by
          apply finSum_congr; intro r
          rw [hstep r, linMap_linComb]; rfl
        rw [hstep2, finSum_swap]; rfl
      rw [hlhs]
      have hrhs : finSum (fun q => linComb (fun r => θ₂.mat gh.2 r q) (fun r => (Fs r).toFun (fun p => w (finPairIdx p q))) i) =
          finSum (fun q => matVec (ρ.mat (grpG.one, gh.2)) ((Fs q).toFun (fun p => w (finPairIdx p q))) i) :=
        finSum_congr (fun q => (congrFun (hFs_H gh.2 q _) i).symm)
      rw [hrhs]; dsimp only [matVec]
      conv_rhs => arg 1; ext j; rw [← finSum_mul_left]
      rw [finSum_swap]
    conv_lhs => rw [hsplit_gh, (kroneckerRep θ₁ θ₂).map_mul, matVec_mul, h2, h1]
    conv_rhs => rw [hsplit_gh, ρ.map_mul, matVec_mul]
  let imEv : VecSubspace K d :=
    { mem := fun y => ∃ w, ev.toFun w = y
      zero_mem := ⟨vecZero, linMap_zero ev⟩
      add_mem := fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨vecAdd w₁ w₂, by rw [ev.map_add, h₁, h₂]⟩
      smul_mem := fun c _ ⟨w, hw⟩ => ⟨vecScale c w, by rw [ev.map_smul, hw]⟩ }
  have himEv_inv : IsGInvSubspace ρ imEv := fun gh _ ⟨w, hw⟩ =>
    ⟨matVec ((kroneckerRep θ₁ θ₂).mat gh) w, by rw [hev_int, hw]⟩
  have hev_surj : Function.Surjective ev.toFun := by
    rcases hirr.2 imEv himEv_inv with h0 | htop
    · have hne : (stdBasis (K := K) (finPairIdx ⟨0, hd₁_pos⟩ ⟨0, hd₂_pos⟩) : Vec K (d₁ * d₂)) ≠ vecZero := fun hz =>
        one_ne_zero (α := K) (by simpa [stdBasis, vecZero] using congrFun hz (finPairIdx ⟨0, hd₁_pos⟩ ⟨0, hd₂_pos⟩))
      have h1 := h0 _ ⟨stdBasis (finPairIdx ⟨0, hd₁_pos⟩ ⟨0, hd₂_pos⟩), rfl⟩
      rw [← linMap_zero ev] at h1
      exact False.elim (hne (hev_inj h1))
    · exact htop
  let invEv : Vec K d → Vec K (d₁ * d₂) := fun y => Classical.choose (hev_surj y)
  have hright : ∀ y, ev.toFun (invEv y) = y := fun y => Classical.choose_spec (hev_surj y)
  have hleft : ∀ w, invEv (ev.toFun w) = w := fun w => hev_inj (hright (ev.toFun w))
  exact ⟨d₁, d₂, θ₁, θ₂, hθ₁_irr, hθ₂_irr,
    ⟨{ toFun := ev.toFun, invFun := invEv, left_inv := hleft, right_inv := hright,
       map_add := ev.map_add, map_smul := ev.map_smul, intertwine := hev_int }⟩⟩

private theorem part1_prod {K G H : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n m : Nat} (grpG : FinGrp G n) (grpH : FinGrp H m)
    (hG : IsMGroup K grpG) (hH : IsMGroup K grpH) :
    IsMGroup K (prodGrp grpG grpH) := by
  intro d ρ hirr
  rcases irred_prod_decomp hK grpG grpH ρ hirr with ⟨d₁, d₂, θ₁, θ₂, hθ₁, hθ₂, ⟨e⟩⟩
  have hmon := kroneckerRep_monomial (hG d₁ θ₁ hθ₁) (hH d₂ θ₂ hθ₂)
  rcases hmon with ⟨H', m', T', χ', ρ', hρ', ⟨e'⟩⟩
  exact ⟨H', m', T', χ', ρ', hρ', ⟨repIso_trans (repIso_symm e) e'⟩⟩

-- ============================================================================
-- Section 4c: Base Group, Iterated Kronecker Product, and Wreath Product Theorem
-- ============================================================================

private def finProd {K : Type} [Field K] {d : Nat} (f : Fin d → K) : K :=
  (List.finRange d).foldl (fun acc i => acc * f i) 1

private theorem foldl_mul_shift {K : Type} [Field K] {α : Type} (l : List α)
    (f : α → K) (a : K) :
    l.foldl (fun acc x => acc * f x) a = a * l.foldl (fun acc x => acc * f x) 1 := by
  induction l generalizing a with
  | nil => dsimp only [List.foldl]; exact (mul_one a).symm
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [ih (a * f x), ih (1 * f x), one_mul, mul_assoc]

private theorem finProd_congr {K : Type} [Field K] {d : Nat} {f g : Fin d → K}
    (h : ∀ i, f i = g i) : finProd f = finProd g := by
  have : f = g := funext h
  rw [this]

private theorem finProd_one {K : Type} [Field K] {d : Nat} :
    finProd (K := K) (d := d) (fun _ => 1) = 1 := by
  dsimp only [finProd]
  have : ∀ (l : List (Fin d)), l.foldl (fun acc _ => acc * (1 : K)) 1 = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons _ xs ih => dsimp only [List.foldl]; rw [mul_one]; exact ih
  exact this _

private theorem finProd_mul {K : Type} [Field K] {d : Nat} (f g : Fin d → K) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  dsimp only [finProd]
  have : ∀ (l : List (Fin d)),
      l.foldl (fun acc i => acc * (f i * g i)) 1 =
      l.foldl (fun acc i => acc * f i) 1 * l.foldl (fun acc i => acc * g i) 1 := by
    intro l; induction l with
    | nil => dsimp only [List.foldl]; exact (mul_one 1).symm
    | cons x xs ih =>
      dsimp only [List.foldl]
      rw [one_mul, one_mul, one_mul, foldl_mul_shift xs (fun i => f i * g i),
        foldl_mul_shift xs f, foldl_mul_shift xs g, ih, mul_mul_mul_comm]
  exact this _

private theorem finProd_snoc {K : Type} [Field K] {d : Nat} (f : Fin (d + 1) → K) :
    finProd f = finProd (fun i : Fin d => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * f ⟨d, Nat.lt_succ_self d⟩ := by
  dsimp only [finProd]
  have hrange : List.finRange (d + 1) =
      (List.finRange d).map (fun i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ++ [⟨d, Nat.lt_succ_self d⟩] := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro k h1 h2
      rw [List.getElem_finRange]
      by_cases hk : k < d
      · rw [List.getElem_append_left (by simp [List.length_finRange]; exact hk)]
        rw [List.getElem_map, List.getElem_finRange]; apply Fin.ext; rfl
      · have hkd : k = d := by
          have hk' : k < d + 1 := by simpa [List.length_finRange] using h1
          omega
        subst hkd
        rw [List.getElem_append_right (by simp [List.length_finRange])]
        simp [List.length_finRange]
  rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]

private theorem finProd_bij {K : Type} [Field K] {d : Nat}
    (e eInv : Fin d → Fin d) (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j)
    (f : Fin d → K) :
    finProd (fun i => f (e i)) = finProd f := by
  have hperm : ∀ (l₁ l₂ : List (Fin d)), l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      l₁.foldl (fun acc i => acc * f i) 1 = l₂.foldl (fun acc i => acc * f i) 1 := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hiff
      cases l₂ with
      | nil => rfl
      | cons b _ => exact False.elim ((hiff b).mpr List.mem_cons_self |> List.not_mem_nil)
    | cons a as ih =>
      intro l₂ hnd1 hnd2 hiff
      rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hnd_as⟩
      have ha_in : a ∈ l₂ := (hiff a).mp List.mem_cons_self
      -- Split l₂ at a: l₂ = pre ++ a :: post
      have hsplit : ∀ (l : List (Fin d)), a ∈ l → l.Nodup →
          l.foldl (fun acc i => acc * f i) 1 =
          f a * (l.erase a).foldl (fun acc i => acc * f i) 1 := by
        intro l
        induction l with
        | nil => intro h; exact False.elim (List.not_mem_nil h)
        | cons x xs ihx =>
          intro hin hnd
          rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
          by_cases hxa : x = a
          · subst hxa
            dsimp only [List.foldl]
            rw [List.erase_cons_head, one_mul, foldl_mul_shift]
          · have hmem_xs : a ∈ xs := by
              rcases List.mem_cons.mp hin with rfl | h
              · exact False.elim (hxa rfl)
              · exact h
            have her : (x :: xs).erase a = x :: xs.erase a := List.erase_cons_tail (by simp [hxa])
            rw [her]
            dsimp only [List.foldl]
            rw [one_mul, foldl_mul_shift xs, foldl_mul_shift (xs.erase a), ihx hmem_xs hnd_xs, mul_left_comm]
      have hnd_er : (l₂.erase a).Nodup := hnd2.erase a
      have hnot_mem_er : ∀ (l : List (Fin d)), l.Nodup → a ∉ l.erase a := by
        intro l; induction l with
        | nil => intro _; exact List.not_mem_nil
        | cons x xs ihx =>
          intro hnd
          rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
          by_cases hxa : x = a
          · subst hxa; rw [List.erase_cons_head]; exact hx_not
          · rw [List.erase_cons_tail (by simp [hxa])]
            intro hm; rcases List.mem_cons.mp hm with rfl | h
            · exact hxa rfl
            · exact ihx hnd_xs h
      have hiff_er : ∀ z, z ∈ as ↔ z ∈ l₂.erase a := fun z => by
        constructor
        · intro hz
          have hne : z ≠ a := fun h => ha_not (h ▸ hz)
          exact (List.mem_erase_of_ne hne).mpr ((hiff z).mp (List.mem_cons_of_mem a hz))
        · intro hz
          have hne : z ≠ a := fun h => hnot_mem_er l₂ hnd2 (h ▸ hz)
          have hin2 : z ∈ l₂ := List.mem_of_mem_erase hz
          rcases List.mem_cons.mp ((hiff z).mpr hin2) with rfl | h
          · exact False.elim (hne rfl)
          · exact h
      rw [hsplit l₂ ha_in hnd2]
      dsimp only [List.foldl]
      rw [one_mul, foldl_mul_shift as, ih (l₂.erase a) hnd_as hnd_er hiff_er]
  dsimp only [finProd]
  rw [← List.foldl_map (g := fun acc i => acc * f i) (f := e)]
  apply hperm ((List.finRange d).map e) (List.finRange d)
  · exact list_nodup_map_of_inj (fun i j h => by rw [← hl i, ← hl j, h]) (List.nodup_finRange d)
  · exact List.nodup_finRange d
  · intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _; exact List.mem_map.mpr ⟨eInv x, List.mem_finRange _, hr x⟩

private theorem encodeDigits_decodeDigits (n t : Nat) (x : Fin (n ^ t)) :
    encodeDigits n t (decodeDigits n t x) = x := by
  induction t with
  | zero =>
    apply Fin.ext; dsimp only [encodeDigits]
    exact (Nat.lt_one_iff.mp x.2).symm
  | succ t ih =>
    apply Fin.ext; dsimp only [encodeDigits]
    have hfun : (fun i : Fin t => decodeDigits n (t + 1) x ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        decodeDigits n t ⟨x.1 / n, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq x.2 (by rw [Nat.pow_succ, Nat.mul_comm]))⟩ := by
      funext i; dsimp only [decodeDigits]; rw [dif_pos i.2]
    rw [hfun, ih]
    have hlast : (decodeDigits n (t + 1) x ⟨t, Nat.lt_succ_self t⟩).1 = x.1 % n := by
      dsimp only [decodeDigits]; rw [dif_neg (Nat.lt_irrefl t)]
    rw [hlast]; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

private theorem decodeDigits_encodeDigits (n t : Nat) (f : Fin t → Fin n) :
    decodeDigits n t (encodeDigits n t f) = f := by
  induction t with
  | zero => funext i; exact Fin.elim0 i
  | succ t ih =>
    funext i
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (f ⟨t, Nat.lt_succ_self t⟩).2
    dsimp only [decodeDigits, encodeDigits]
    by_cases hi : i.1 < t
    · rw [dif_pos hi]
      have hd : ((encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 * n +
          (f ⟨t, Nat.lt_succ_self t⟩).1) / n =
          (encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn,
          Nat.div_eq_of_lt (f ⟨t, Nat.lt_succ_self t⟩).2, Nat.add_zero]
      have hfin : (⟨((encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 * n +
          (f ⟨t, Nat.lt_succ_self t⟩).1) / n,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
            (encodeDigits n (t + 1) f).2 (by rw [Nat.pow_succ, Nat.mul_comm]))⟩ : Fin (n ^ t)) =
          encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := Fin.ext hd
      rw [hfin, ih]
    · rw [dif_neg hi]
      have hi_eq : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi))
      rw [hi_eq]; apply Fin.ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f ⟨t, Nat.lt_succ_self t⟩).2]

private def baseGrp {N : Type} {n : Nat} (grpN : FinGrp N n) (k : Nat) :
    FinGrp (Fin k → N) (n ^ k) where
  one := fun _ => grpN.one
  mul f g := fun i => grpN.mul (f i) (g i)
  inv f := fun i => grpN.inv (f i)
  mul_assoc f g h := funext (fun i => grpN.mul_assoc (f i) (g i) (h i))
  one_mul f := funext (fun i => grpN.one_mul (f i))
  mul_one f := funext (fun i => grpN.mul_one (f i))
  mul_left_inv f := funext (fun i => grpN.mul_left_inv (f i))
  mul_right_inv f := funext (fun i => grpN.mul_right_inv (f i))
  toFin f := encodeDigits n k (fun i => grpN.toFin (f i))
  ofFin x := fun i => grpN.ofFin (decodeDigits n k x i)
  toFin_ofFin x := by
    dsimp only
    have hfun : (fun i => grpN.toFin (grpN.ofFin (decodeDigits n k x i))) = decodeDigits n k x :=
      funext (fun i => grpN.toFin_ofFin _)
    rw [hfun, encodeDigits_decodeDigits]
  ofFin_toFin f := by
    change (fun i => grpN.ofFin (decodeDigits n k (encodeDigits n k (fun j => grpN.toFin (f j))) i)) = f
    rw [decodeDigits_encodeDigits]
    funext i; exact grpN.ofFin_toFin (f i)

private def prodToBaseSucc {N : Type} {n : Nat} (grpN : FinGrp N n) (k : Nat) :
    GrpHom (prodGrp (baseGrp grpN k) grpN) (baseGrp grpN (k + 1)) where
  toFun p i := if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2
  map_one := funext (fun i => by dsimp only [prodGrp, baseGrp]; split <;> rfl)
  map_mul a b := funext (fun i => by dsimp only [prodGrp, baseGrp]; split <;> rfl)

private def baseSuccToProd {N : Type} {n : Nat} (grpN : FinGrp N n) (k : Nat) :
    GrpHom (baseGrp grpN (k + 1)) (prodGrp (baseGrp grpN k) grpN) where
  toFun f := (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩, f ⟨k, Nat.lt_succ_self k⟩)
  map_one := rfl
  map_mul _ _ := rfl

private theorem prodToBaseSucc_left {N : Type} {n : Nat} (grpN : FinGrp N n) (k : Nat)
    (p : (Fin k → N) × N) :
    (baseSuccToProd grpN k).toFun ((prodToBaseSucc grpN k).toFun p) = p := by
  apply Prod.ext
  · funext i; dsimp only [baseSuccToProd, prodToBaseSucc]; rw [dif_pos i.2]
  · dsimp only [baseSuccToProd, prodToBaseSucc]; rw [dif_neg (Nat.lt_irrefl k)]

private theorem prodToBaseSucc_right {N : Type} {n : Nat} (grpN : FinGrp N n) (k : Nat)
    (f : Fin (k + 1) → N) :
    (prodToBaseSucc grpN k).toFun ((baseSuccToProd grpN k).toFun f) = f := by
  funext i; dsimp only [baseSuccToProd, prodToBaseSucc]
  by_cases hi : i.1 < k
  · rw [dif_pos hi]
  · rw [dif_neg hi]
    have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi))
    rw [hi_eq]

private theorem baseGrp_mgroup {K N : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n : Nat} (grpN : FinGrp N n) (hN : IsMGroup K grpN) (k : Nat) :
    IsMGroup K (baseGrp grpN k) := by
  induction k with
  | zero =>
    apply part1_abelian hK
    intro a b; funext i; exact Fin.elim0 i
  | succ k ih =>
    apply part1_quotient (prodGrp (baseGrp grpN k) grpN) (baseGrp grpN (k + 1)) (prodToBaseSucc grpN k)
    · intro f; exact ⟨(baseSuccToProd grpN k).toFun f, prodToBaseSucc_right grpN k f⟩
    · exact part1_prod hK (baseGrp grpN k) grpN ih hN

-- Pullback representation along a group homomorphism
private def pullbackRep {K G H : Type} [Field K] {n m d : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m} (f : GrpHom grpG grpH) (ρ : MatRep K grpH d) :
    MatRep K grpG d where
  mat g := ρ.mat (f.toFun g)
  map_one := by rw [f.map_one, ρ.map_one]
  map_mul a b := by rw [f.map_mul, ρ.map_mul]

private theorem pullbackRep_irred_of_surj {K G H : Type} [Field K] {n m d : Nat}
    {grpG : FinGrp G n} {grpH : FinGrp H m} (f : GrpHom grpG grpH) (hsurj : IsGrpSurj f)
    {ρ : MatRep K grpH d} (hirr : IsIrred ρ) :
    IsIrred (pullbackRep f ρ) := by
  refine ⟨hirr.1, fun W hW => hirr.2 W (fun h v hv => ?_)⟩
  rcases hsurj h with ⟨g, rfl⟩
  exact hW g v hv

-- Coordinate embedding N → baseGrp grpN k at coordinate i
private def coordEmbed {N : Type} {n : Nat} (grpN : FinGrp N n) {k : Nat} (i : Fin k) :
    GrpHom grpN (baseGrp grpN k) where
  toFun a j := if j = i then a else grpN.one
  map_one := funext (fun j => by dsimp only [baseGrp]; split <;> rfl)
  map_mul a b := funext (fun j => by
    dsimp only [baseGrp]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg h, grpN.mul_one])

-- Every irrep of baseGrp grpN k has uniform Kronecker decomposition into irreps of grpN;
-- here we prove directly: if θ is an irrep of baseGrp grpN k, then there exist irreps ψ : Fin k → ...
-- such that for each i, every nonzero intertwiner from an irrep η of N into pullbackRep (coordEmbed i) θ
-- gives η ≅ ψ i, AND if all ψ i are isomorphic to a single rep ψ₀ of dim m, then θ ≅ iterKronConst ψ₀ k.

private def iterKronConst {K N : Type} [Field K] {n m : Nat} {grpN : FinGrp N n}
    (ψ : MatRep K grpN m) (k : Nat) : MatRep K (baseGrp grpN k) (m ^ k) where
  mat f i j := finProd (fun x : Fin k => ψ.mat (f x) (decodeDigits m k i x) (decodeDigits m k j x))
  map_one := by
    funext i j
    dsimp only [baseGrp, matId]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
      have h1 : (fun x : Fin k => ψ.mat grpN.one (decodeDigits m k i x) (decodeDigits m k i x)) = fun _ => 1 :=
        funext (fun x => by rw [ψ.map_one]; dsimp only [matId]; rw [if_pos rfl])
      rw [h1]; exact finProd_one
    · rw [if_neg hij]
      have hex : ∃ x : Fin k, decodeDigits m k i x ≠ decodeDigits m k j x := by
        by_contra hall
        apply hij
        rw [← encodeDigits_decodeDigits m k i, ← encodeDigits_decodeDigits m k j]
        congr 1; funext x
        by_contra hne; exact hall ⟨x, hne⟩
      rcases hex with ⟨x₀, hx₀⟩
      have hzero_in : ∀ (l : List (Fin k)) (g : Fin k → K), x₀ ∈ l → g x₀ = 0 →
          l.foldl (fun acc x => acc * g x) 1 = 0 := by
        intro l g; induction l with
        | nil => intro h; exact False.elim (List.not_mem_nil h)
        | cons a as ih =>
          intro hin hg0
          dsimp only [List.foldl]
          rw [one_mul, foldl_mul_shift]
          rcases List.mem_cons.mp hin with rfl | h
          · rw [hg0, zero_mul]
          · rw [ih h hg0, mul_zero]
      apply hzero_in (List.finRange k) _ (List.mem_finRange x₀)
      rw [ψ.map_one]; dsimp only [matId]; exact if_neg hx₀
  map_mul f₁ f₂ := by
    funext i j
    dsimp only [baseGrp, matMul]
    have hstep : ∀ (t : Nat) (a b : Fin t → N) (di dj : Fin t → Fin m),
        finProd (fun x : Fin t => finSum (fun r : Fin m => ψ.mat (a x) (di x) r * ψ.mat (b x) r (dj x))) =
        finSum (fun mid : Fin (m ^ t) =>
          finProd (fun x : Fin t => ψ.mat (a x) (di x) (decodeDigits m t mid x)) *
          finProd (fun x : Fin t => ψ.mat (b x) (decodeDigits m t mid x) (dj x))) := by
      intro t
      induction t with
      | zero =>
        intro a b di dj
        have h1 : finSum (fun mid : Fin (m ^ 0) =>
            finProd (fun x : Fin 0 => ψ.mat (a x) (di x) (decodeDigits m 0 mid x)) *
            finProd (fun x : Fin 0 => ψ.mat (b x) (decodeDigits m 0 mid x) (dj x))) =
            finProd (fun x : Fin 0 => ψ.mat (a x) (di x) (decodeDigits m 0 ⟨0, by simp⟩ x)) *
            finProd (fun x : Fin 0 => ψ.mat (b x) (decodeDigits m 0 ⟨0, by simp⟩ x) (dj x)) :=
          finSum_single ⟨0, by simp⟩ _ (fun mid hmid => False.elim (hmid (Fin.ext (Nat.lt_one_iff.mp mid.2))))
        rw [h1]
        dsimp only [finProd, List.finRange, List.foldl]
        exact (mul_one 1).symm
      | succ t ih =>
        intro a b di dj
        rw [finProd_snoc]
        rw [ih (fun x => a ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (fun x => b ⟨x.1, Nat.lt_succ_of_lt x.2⟩)
               (fun x => di ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (fun x => dj ⟨x.1, Nat.lt_succ_of_lt x.2⟩)]
        rw [← finSum_mul_right]
        have hmul_sum : finSum (fun mid : Fin (m ^ t) =>
            (finProd (fun x : Fin t => ψ.mat (a ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (di ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (decodeDigits m t mid x)) *
             finProd (fun x : Fin t => ψ.mat (b ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (decodeDigits m t mid x) (dj ⟨x.1, Nat.lt_succ_of_lt x.2⟩))) *
            finSum (fun r : Fin m => ψ.mat (a ⟨t, Nat.lt_succ_self t⟩) (di ⟨t, Nat.lt_succ_self t⟩) r *
              ψ.mat (b ⟨t, Nat.lt_succ_self t⟩) r (dj ⟨t, Nat.lt_succ_self t⟩))) =
            finSum (fun mid : Fin (m ^ t) => finSum (fun r : Fin m =>
              (finProd (fun x : Fin t => ψ.mat (a ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (di ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (decodeDigits m t mid x)) *
               ψ.mat (a ⟨t, Nat.lt_succ_self t⟩) (di ⟨t, Nat.lt_succ_self t⟩) r) *
              (finProd (fun x : Fin t => ψ.mat (b ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (decodeDigits m t mid x) (dj ⟨x.1, Nat.lt_succ_of_lt x.2⟩)) *
               ψ.mat (b ⟨t, Nat.lt_succ_self t⟩) r (dj ⟨t, Nat.lt_succ_self t⟩)))) := by
          apply finSum_congr; intro mid
          rw [← finSum_mul_left]
          apply finSum_congr; intro r
          exact mul_mul_mul_comm _ _ _ _
        rw [hmul_sum]
        have hpow : m ^ (t + 1) = m ^ t * m := Nat.pow_succ m t
        let toP : Fin (m ^ (t + 1)) → Fin (m ^ t * m) := fun k => ⟨k.1, Nat.lt_of_lt_of_eq k.2 hpow⟩
        let ofP : Fin (m ^ t * m) → Fin (m ^ (t + 1)) := fun k => ⟨k.1, Nat.lt_of_lt_of_eq k.2 hpow.symm⟩
        rw [← finSum_prod (f := fun mid r =>
          (finProd (fun x : Fin t => ψ.mat (a ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (di ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (decodeDigits m t mid x)) *
           ψ.mat (a ⟨t, Nat.lt_succ_self t⟩) (di ⟨t, Nat.lt_succ_self t⟩) r) *
          (finProd (fun x : Fin t => ψ.mat (b ⟨x.1, Nat.lt_succ_of_lt x.2⟩) (decodeDigits m t mid x) (dj ⟨x.1, Nat.lt_succ_of_lt x.2⟩)) *
           ψ.mat (b ⟨t, Nat.lt_succ_self t⟩) r (dj ⟨t, Nat.lt_succ_self t⟩)))]
        symm
        rw [finSum_bij toP ofP (fun _ => rfl) (fun _ => rfl) (fun k =>
          finProd (fun x : Fin (t + 1) => ψ.mat (a x) (di x) (decodeDigits m (t + 1) (ofP k) x)) *
          finProd (fun x : Fin (t + 1) => ψ.mat (b x) (decodeDigits m (t + 1) (ofP k) x) (dj x)))]
        apply finSum_congr; intro k
        rw [finProd_snoc, finProd_snoc]
        have hmpos : 0 < m := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)
        have hdec_init : ∀ x : Fin t, decodeDigits m (t + 1) (ofP k) ⟨x.1, Nat.lt_succ_of_lt x.2⟩ =
            decodeDigits m t (finPairFst k) x := fun x => by
          dsimp only [decodeDigits, ofP, finPairFst]; rw [dif_pos x.2]
        have hdec_last : decodeDigits m (t + 1) (ofP k) ⟨t, Nat.lt_succ_self t⟩ = finPairSnd k := by
          dsimp only [decodeDigits, ofP, finPairSnd]; rw [dif_neg (Nat.lt_irrefl t)]
        simp only [hdec_init, hdec_last]
    have hmul : finProd (fun x : Fin k => ψ.mat (grpN.mul (f₁ x) (f₂ x)) (decodeDigits m k i x) (decodeDigits m k j x)) =
        finProd (fun x : Fin k => finSum (fun r : Fin m =>
          ψ.mat (f₁ x) (decodeDigits m k i x) r * ψ.mat (f₂ x) r (decodeDigits m k j x))) :=
      finProd_congr (fun x => by rw [ψ.map_mul]; rfl)
    rw [hmul, hstep]

private theorem irred_baseGrp_uniform {K N : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n : Nat} (grpN : FinGrp N n) (k : Nat) :
    ∀ {d : Nat} (θ : MatRep K (baseGrp grpN k) d), IsIrred θ →
      ∃ (ψs : Fin k → Σ m : Nat, MatRep K grpN m),
        (∀ i, IsIrred (ψs i).2) ∧
        (∀ i : Fin k, ∀ {d' : Nat} (η : MatRep K grpN d'), IsIrred η →
          (∃ L : LinMap K d' d, (∃ v, L.toFun v ≠ vecZero) ∧
            ∀ a v, L.toFun (matVec (η.mat a) v) = matVec ((pullbackRep (coordEmbed grpN i) θ).mat a) (L.toFun v)) →
          Nonempty (RepIso η (ψs i).2)) ∧
        (∀ i : Fin k, ∃ L : LinMap K (ψs i).1 d, (∃ v, L.toFun v ≠ vecZero) ∧
          ∀ a v, L.toFun (matVec ((ψs i).2.mat a) v) = matVec ((pullbackRep (coordEmbed grpN i) θ).mat a) (L.toFun v)) ∧
        (∀ (m : Nat) (ψ₀ : MatRep K grpN m), (∀ i : Fin k, Nonempty (RepIso (ψs i).2 ψ₀)) →
          Nonempty (RepIso θ (iterKronConst ψ₀ k))) := by
  induction k with
  | zero =>
    intro d θ hirr
    have h1 : d = 1 := by
      have hab : IsAbelian (baseGrp grpN 0) := fun a b => funext (fun i => Fin.elim0 i)
      rcases part1_abelian hK (baseGrp grpN 0) hab d θ hirr with ⟨H, m, T, χ, ρ', hρ', ⟨e⟩⟩
      have hm1 : m = 1 := by
        have hall : ∀ i : Fin m, i = T.idx (baseGrp grpN 0).one := fun i => by
          have h := (T.unique i (baseGrp grpN 0).one H.one_mem).1
          have hr : (baseGrp grpN 0).mul (T.rep i) (baseGrp grpN 0).one = (baseGrp grpN 0).one :=
            funext (fun x => Fin.elim0 x)
          rw [hr] at h; exact h.symm
        have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (T.idx (baseGrp grpN 0).one).2
        by_contra hne
        have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
          rw [hall ⟨0, by omega⟩, hall ⟨1, by omega⟩]
        have h01' : (0 : Nat) = 1 := congrArg Fin.val h01
        omega
      rw [repIso_dim_eq e, hm1]
    subst h1
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun m ψ₀ _ => ?_⟩
    have hmat : ∀ f, θ.mat f = (iterKronConst ψ₀ 0).mat f := fun f => by
      have hf : f = (baseGrp grpN 0).one := funext (fun i => Fin.elim0 i)
      rw [hf, θ.map_one, (iterKronConst ψ₀ 0).map_one]; rfl
    exact ⟨{
      toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl,
      intertwine := fun f v => by rw [hmat f]; rfl }⟩
  | succ k ih =>
    intro d θ hirr
    let θP : MatRep K (prodGrp (baseGrp grpN k) grpN) d := pullbackRep (prodToBaseSucc grpN k) θ
    have hθP_irr : IsIrred θP := pullbackRep_irred_of_surj (prodToBaseSucc grpN k)
      (fun f => ⟨(baseSuccToProd grpN k).toFun f, prodToBaseSucc_right grpN k f⟩) hirr
    rcases irred_prod_decomp hK (baseGrp grpN k) grpN θP hθP_irr with
      ⟨d₁, d₂, θ₁, θ₂, hθ₁_irr, hθ₂_irr, ⟨eP⟩⟩
    rcases ih θ₁ hθ₁_irr with ⟨ψs1, hψ1_irr, hψ1_uniq, hψ1_ex, hψ1_kron⟩
    let ψs : Fin (k + 1) → Σ m : Nat, MatRep K grpN m := fun i =>
      if h : i.1 < k then ψs1 ⟨i.1, h⟩ else ⟨d₂, θ₂⟩
    have hψ_irr : ∀ i, IsIrred (ψs i).2 := fun i => by
      dsimp only [ψs]
      by_cases hi : i.1 < k
      · rw [dif_pos hi]; exact hψ1_irr ⟨i.1, hi⟩
      · rw [dif_neg hi]; exact hθ₂_irr
    have hcoord_lt : ∀ (i : Fin (k + 1)) (hi : i.1 < k) (a : N),
        (coordEmbed grpN i).toFun a = (prodToBaseSucc grpN k).toFun ((coordEmbed grpN ⟨i.1, hi⟩).toFun a, grpN.one) := by
      intro i hi a; funext j; dsimp only [coordEmbed, prodToBaseSucc]
      by_cases hj : j.1 < k
      · rw [dif_pos hj]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hji, if_neg (fun h : (⟨j.1, hj⟩ : Fin k) = ⟨i.1, hi⟩ => hji (Fin.ext (congrArg (Fin.val (n := k)) h)))]
      · rw [dif_neg hj, if_neg (fun h => hj (by rw [h]; exact hi))]
    have hcoord_last : ∀ (i : Fin (k + 1)) (hi : ¬ i.1 < k) (a : N),
        (coordEmbed grpN i).toFun a = (prodToBaseSucc grpN k).toFun ((baseGrp grpN k).one, a) := by
      intro i hi a
      have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi))
      subst hi_eq; funext j; dsimp only [coordEmbed, prodToBaseSucc, baseGrp]
      by_cases hj : j.1 < k
      · rw [dif_pos hj, if_neg (fun h => Nat.ne_of_lt hj (congrArg Fin.val h))]
      · rw [dif_neg hj, if_pos (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hj)))]
    have heP_zero : eP.toFun vecZero = vecZero := by
      have h := eP.map_smul 0 vecZero
      simp only [vecScale_zero] at h; exact h
    have heP_inv_zero : eP.invFun vecZero = vecZero := by
      have h := (repIso_symm eP).map_smul 0 vecZero
      change eP.invFun (vecScale 0 vecZero) = vecScale 0 (eP.invFun vecZero) at h
      simp only [vecScale_zero] at h; exact h
    refine ⟨ψs, hψ_irr, ?_, ?_, ?_⟩
    · intro i d' η hη ⟨L, ⟨v₀, hv₀⟩, hLint⟩
      let L' : LinMap K d' (d₁ * d₂) :=
        { toFun := fun v => eP.invFun (L.toFun v)
          map_add := fun u v => by rw [L.map_add]; exact (repIso_symm eP).map_add _ _
          map_smul := fun c v => by rw [L.map_smul]; exact (repIso_symm eP).map_smul _ _ }
      have hL'_ne : L'.toFun v₀ ≠ vecZero := fun h0 => hv₀ (by
        have h := congrArg eP.toFun h0
        dsimp only [L'] at h
        rw [eP.right_inv, heP_zero] at h; exact h)
      have hex_idx : ∃ p : Fin d₁, ∃ q : Fin d₂, L'.toFun v₀ (finPairIdx p q) ≠ 0 := by
        by_contra hall
        apply hL'_ne; funext idx
        by_contra hne
        exact hall ⟨finPairFst idx, finPairSnd idx, by rw [finPairIdx_fst_snd]; exact hne⟩
      rcases hex_idx with ⟨p₀, q₀, hpq₀⟩
      by_cases hi : i.1 < k
      · let M : LinMap K d' d₁ :=
          { toFun := fun v p => L'.toFun v (finPairIdx p q₀)
            map_add := fun u v => by funext p; rw [L'.map_add]; rfl
            map_smul := fun c v => by funext p; rw [L'.map_smul]; rfl }
        have hM_ne : M.toFun v₀ ≠ vecZero := fun h0 => hpq₀ (congrFun h0 p₀)
        have hM_int : ∀ a v, M.toFun (matVec (η.mat a) v) =
            matVec ((pullbackRep (coordEmbed grpN ⟨i.1, hi⟩) θ₁).mat a) (M.toFun v) := fun a v => by
          funext p
          have h1 : L'.toFun (matVec (η.mat a) v) =
              matVec ((kroneckerRep θ₁ θ₂).mat ((coordEmbed grpN ⟨i.1, hi⟩).toFun a, grpN.one)) (L'.toFun v) := by
            dsimp only [L']
            rw [hLint a v]
            change eP.invFun (matVec (θ.mat ((coordEmbed grpN i).toFun a)) (L.toFun v)) = _
            rw [hcoord_lt i hi a]
            exact (repIso_symm eP).intertwine ((coordEmbed grpN ⟨i.1, hi⟩).toFun a, grpN.one) (L.toFun v)
          have h2 := congrFun h1 (finPairIdx p q₀)
          dsimp only [M]
          rw [h2]; dsimp only [matVec, kroneckerRep, pullbackRep]
          rw [θ₂.map_one, finSum_prod_fn, finSum_swap, finSum_single q₀]
          · apply finSum_congr; intro a'
            rw [finPairFst_idx, finPairFst_idx, finPairSnd_idx, finPairSnd_idx]
            dsimp only [matId]; rw [if_pos rfl, mul_one]
          · intro q' hq'
            have h0 : (fun a' => (θ₁.mat ((coordEmbed grpN ⟨i.1, hi⟩).toFun a) (finPairFst (finPairIdx p q₀))
                (finPairFst (finPairIdx a' q')) *
                matId d₂ (finPairSnd (finPairIdx p q₀)) (finPairSnd (finPairIdx a' q'))) *
                L'.toFun v (finPairIdx a' q')) = fun _ => 0 := by
              funext a'; rw [finPairSnd_idx, finPairSnd_idx]; dsimp only [matId]; rw [if_neg hq'.symm, mul_zero, zero_mul]
            rw [h0]; exact finSum_zero
        have hiso1 := hψ1_uniq ⟨i.1, hi⟩ η hη ⟨M, ⟨v₀, hM_ne⟩, hM_int⟩
        dsimp only [ψs]; rw [dif_pos hi]; exact hiso1
      · let M : LinMap K d' d₂ :=
          { toFun := fun v q => L'.toFun v (finPairIdx p₀ q)
            map_add := fun u v => by funext q; rw [L'.map_add]; rfl
            map_smul := fun c v => by funext q; rw [L'.map_smul]; rfl }
        have hM_ne : M.toFun v₀ ≠ vecZero := fun h0 => hpq₀ (congrFun h0 q₀)
        have hM_int : ∀ a v, M.toFun (matVec (η.mat a) v) = matVec (θ₂.mat a) (M.toFun v) := fun a v => by
          funext q
          have h1 : L'.toFun (matVec (η.mat a) v) =
              matVec ((kroneckerRep θ₁ θ₂).mat ((baseGrp grpN k).one, a)) (L'.toFun v) := by
            dsimp only [L']
            rw [hLint a v]
            change eP.invFun (matVec (θ.mat ((coordEmbed grpN i).toFun a)) (L.toFun v)) = _
            rw [hcoord_last i hi a]
            exact (repIso_symm eP).intertwine ((baseGrp grpN k).one, a) (L.toFun v)
          have h2 := congrFun h1 (finPairIdx p₀ q)
          dsimp only [M]
          rw [h2]; dsimp only [matVec, kroneckerRep]
          rw [θ₁.map_one, finSum_prod_fn, finSum_single p₀]
          · apply finSum_congr; intro q'
            rw [finPairFst_idx, finPairFst_idx, finPairSnd_idx, finPairSnd_idx]
            dsimp only [matId]; rw [if_pos rfl, one_mul]
          · intro p' hp'
            have h0 : (fun q' => (matId d₁ (finPairFst (finPairIdx p₀ q)) (finPairFst (finPairIdx p' q')) *
                θ₂.mat a (finPairSnd (finPairIdx p₀ q)) (finPairSnd (finPairIdx p' q'))) *
                L'.toFun v (finPairIdx p' q')) = fun _ => 0 := by
              funext q'; rw [finPairFst_idx, finPairFst_idx]; dsimp only [matId]; rw [if_neg hp'.symm, zero_mul, zero_mul]
            rw [h0]; exact finSum_zero
        have hiso2 : Nonempty (RepIso η θ₂) := schur_iso hη hθ₂_irr M hM_int ⟨v₀, hM_ne⟩
        dsimp only [ψs]; rw [dif_neg hi]; exact hiso2
    · intro i
      by_cases hi : i.1 < k
      · rcases hψ1_ex ⟨i.1, hi⟩ with ⟨L1, ⟨v₀, hv₀⟩, hL1_int⟩
        have hd₂_pos : 1 ≤ d₂ := hθ₂_irr.1
        let q₀ : Fin d₂ := ⟨0, hd₂_pos⟩
        let L : LinMap K (ψs1 ⟨i.1, hi⟩).1 d :=
          { toFun := fun v => eP.toFun (fun idx => if finPairSnd idx = q₀ then L1.toFun v (finPairFst idx) else 0)
            map_add := fun u v => by
              rw [← eP.map_add]; congr 1; funext idx; dsimp only [vecAdd]
              split
              · rw [L1.map_add]; rfl
              · rw [add_zero]
            map_smul := fun c v => by
              rw [← eP.map_smul]; congr 1; funext idx; dsimp only [vecScale]
              split
              · rw [L1.map_smul]; rfl
              · rw [mul_zero] }
        have hL_ne : L.toFun v₀ ≠ vecZero := by
          intro h0
          have h1 := congrArg eP.invFun h0
          dsimp only [L] at h1
          rw [eP.left_inv, heP_inv_zero] at h1
          apply hv₀; funext p
          have hp := congrFun h1 (finPairIdx p q₀)
          rw [finPairSnd_idx, if_pos rfl, finPairFst_idx] at hp; exact hp
        have hL_int : ∀ a v, L.toFun (matVec ((ψs1 ⟨i.1, hi⟩).2.mat a) v) =
            matVec ((pullbackRep (coordEmbed grpN i) θ).mat a) (L.toFun v) := fun a v => by
          dsimp only [L, pullbackRep]
          rw [hcoord_lt i hi a]
          change eP.toFun _ = matVec (θP.mat ((coordEmbed grpN ⟨i.1, hi⟩).toFun a, grpN.one)) (eP.toFun _)
          rw [← eP.intertwine]
          congr 1; funext idx
          dsimp only [matVec, kroneckerRep]
          rw [θ₂.map_one, finSum_prod_fn, finSum_swap, finSum_single q₀]
          · by_cases hq : finPairSnd idx = q₀
            · rw [if_pos hq, hL1_int a v]; dsimp only [matVec, pullbackRep]
              apply finSum_congr; intro p'
              rw [finPairFst_idx, finPairSnd_idx, hq]
              dsimp only [matId]; rw [if_pos rfl, mul_one, if_pos rfl]
            · rw [if_neg hq]
              have h0 : (fun p' => (θ₁.mat ((coordEmbed grpN ⟨i.1, hi⟩).toFun a) (finPairFst idx) (finPairFst (finPairIdx p' q₀)) *
                  matId d₂ (finPairSnd idx) (finPairSnd (finPairIdx p' q₀))) *
                  (if finPairSnd (finPairIdx p' q₀) = q₀ then L1.toFun v (finPairFst (finPairIdx p' q₀)) else 0)) =
                  fun _ => 0 := by
                funext p'; rw [finPairSnd_idx]; dsimp only [matId]; rw [if_neg hq, mul_zero, zero_mul]
              rw [h0, finSum_zero]
          · intro q' hq'
            have h0 : (fun p' => (θ₁.mat ((coordEmbed grpN ⟨i.1, hi⟩).toFun a) (finPairFst idx) (finPairFst (finPairIdx p' q')) *
                matId d₂ (finPairSnd idx) (finPairSnd (finPairIdx p' q'))) *
                (if finPairSnd (finPairIdx p' q') = q₀ then L1.toFun v (finPairFst (finPairIdx p' q')) else 0)) =
                fun _ => 0 := by
              funext p'; rw [finPairSnd_idx, if_neg hq', mul_zero]
            rw [h0]; exact finSum_zero
        dsimp only [ψs]; rw [dif_pos hi]
        exact ⟨L, ⟨v₀, hL_ne⟩, hL_int⟩
      · have hd₁_pos : 1 ≤ d₁ := hθ₁_irr.1
        let p₀ : Fin d₁ := ⟨0, hd₁_pos⟩
        let L : LinMap K d₂ d :=
          { toFun := fun v => eP.toFun (fun idx => if finPairFst idx = p₀ then v (finPairSnd idx) else 0)
            map_add := fun u v => by
              rw [← eP.map_add]; congr 1; funext idx; dsimp only [vecAdd]
              split
              · rfl
              · rw [add_zero]
            map_smul := fun c v => by
              rw [← eP.map_smul]; congr 1; funext idx; dsimp only [vecScale]
              split
              · rfl
              · rw [mul_zero] }
        let v₀ : Vec K d₂ := stdBasis ⟨0, hθ₂_irr.1⟩
        have hL_ne : L.toFun v₀ ≠ vecZero := by
          intro h0
          have h1 := congrArg eP.invFun h0
          dsimp only [L] at h1
          rw [eP.left_inv, heP_inv_zero] at h1
          have hp := congrFun h1 (finPairIdx p₀ ⟨0, hθ₂_irr.1⟩)
          rw [finPairFst_idx, if_pos rfl, finPairSnd_idx] at hp
          dsimp only [v₀, stdBasis, vecZero] at hp
          rw [if_pos rfl] at hp
          exact one_ne_zero hp
        have hL_int : ∀ a v, L.toFun (matVec (θ₂.mat a) v) =
            matVec ((pullbackRep (coordEmbed grpN i) θ).mat a) (L.toFun v) := fun a v => by
          dsimp only [L, pullbackRep]
          rw [hcoord_last i hi a]
          change eP.toFun _ = matVec (θP.mat ((baseGrp grpN k).one, a)) (eP.toFun _)
          rw [← eP.intertwine]
          congr 1; funext idx
          dsimp only [matVec, kroneckerRep]
          rw [θ₁.map_one, finSum_prod_fn, finSum_single p₀]
          · by_cases hp : finPairFst idx = p₀
            · rw [if_pos hp]
              apply finSum_congr; intro q'
              rw [finPairFst_idx, finPairSnd_idx, hp]
              dsimp only [matId]; rw [if_pos rfl, one_mul, if_pos rfl]
            · rw [if_neg hp]
              have h0 : (fun q' => (matId d₁ (finPairFst idx) (finPairFst (finPairIdx p₀ q')) *
                  θ₂.mat a (finPairSnd idx) (finPairSnd (finPairIdx p₀ q'))) *
                  (if finPairFst (finPairIdx p₀ q') = p₀ then v (finPairSnd (finPairIdx p₀ q')) else 0)) =
                  fun _ => 0 := by
                funext q'; rw [finPairFst_idx]; dsimp only [matId]; rw [if_neg hp, zero_mul, zero_mul]
              rw [h0, finSum_zero]
          · intro p' hp'
            have h0 : (fun q' => (matId d₁ (finPairFst idx) (finPairFst (finPairIdx p' q')) *
                θ₂.mat a (finPairSnd idx) (finPairSnd (finPairIdx p' q'))) *
                (if finPairFst (finPairIdx p' q') = p₀ then v (finPairSnd (finPairIdx p' q')) else 0)) =
                fun _ => 0 := by
              funext q'; rw [finPairFst_idx, if_neg hp', mul_zero]
            rw [h0]; exact finSum_zero
        dsimp only [ψs]; rw [dif_neg hi]
        exact ⟨L, ⟨v₀, hL_ne⟩, hL_int⟩
    · intro m ψ₀ hall_iso
      have hall1 : ∀ i : Fin k, Nonempty (RepIso (ψs1 i).2 ψ₀) := fun i => by
        have h := hall_iso ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        dsimp only [ψs] at h; rw [dif_pos i.2] at h; exact h
      have hlast : Nonempty (RepIso θ₂ ψ₀) := by
        have h := hall_iso ⟨k, Nat.lt_succ_self k⟩
        dsimp only [ψs] at h; rw [dif_neg (Nat.lt_irrefl k)] at h; exact h
      rcases hψ1_kron m ψ₀ hall1 with ⟨e1⟩
      rcases hlast with ⟨e2⟩
      have eKron : RepIso (kroneckerRep θ₁ θ₂) (kroneckerRep (iterKronConst ψ₀ k) ψ₀) :=
        kroneckerRep_iso e1 e2
      have eComb : RepIso θP (kroneckerRep (iterKronConst ψ₀ k) ψ₀) :=
        repIso_trans (repIso_symm eP) eKron
      have hpow : m ^ (k + 1) = m ^ k * m := Nat.pow_succ m k
      let toP : Fin (m ^ (k + 1)) → Fin (m ^ k * m) := fun idx => ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hpow⟩
      let ofP : Fin (m ^ k * m) → Fin (m ^ (k + 1)) := fun idx => ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hpow.symm⟩
      exact ⟨{
        toFun := fun v idx => eComb.toFun v (toP idx)
        invFun := fun w => eComb.invFun (fun idx => w (ofP idx))
        left_inv := fun v => by
          have h : (fun idx => eComb.toFun v (toP (ofP idx))) = eComb.toFun v := rfl
          rw [h, eComb.left_inv]
        right_inv := fun w => by
          funext idx; rw [eComb.right_inv]
        map_add := fun u v => by funext idx; rw [eComb.map_add]; rfl
        map_smul := fun c v => by funext idx; rw [eComb.map_smul]; rfl
        intertwine := fun f v => by
          funext idx
          have hf : f = (prodToBaseSucc grpN k).toFun ((baseSuccToProd grpN k).toFun f) :=
            (prodToBaseSucc_right grpN k f).symm
          have hint := congrFun (eComb.intertwine ((baseSuccToProd grpN k).toFun f) v) (toP idx)
          change eComb.toFun (matVec (θ.mat f) v) (toP idx) = _
          conv_lhs => rw [hf]
          change eComb.toFun (matVec (θP.mat ((baseSuccToProd grpN k).toFun f)) v) (toP idx) = _
          rw [hint]
          dsimp only [matVec, kroneckerRep, iterKronConst, baseSuccToProd]
          rw [← finSum_bij toP ofP (fun _ => rfl) (fun _ => rfl) (fun j =>
            (finProd (fun x : Fin k => ψ₀.mat (f ⟨x.1, Nat.lt_succ_of_lt x.2⟩)
              (decodeDigits m k (finPairFst (toP idx)) x) (decodeDigits m k (finPairFst j) x)) *
             ψ₀.mat (f ⟨k, Nat.lt_succ_self k⟩) (finPairSnd (toP idx)) (finPairSnd j)) * eComb.toFun v j)]
          apply finSum_congr; intro j
          rw [finProd_snoc]
          have hdec_init : ∀ (a : Fin (m ^ (k + 1))) (x : Fin k),
              decodeDigits m (k + 1) a ⟨x.1, Nat.lt_succ_of_lt x.2⟩ = decodeDigits m k (finPairFst (toP a)) x :=
            fun a x => by dsimp only [decodeDigits, finPairFst, toP]; rw [dif_pos x.2]
          have hdec_last : ∀ a : Fin (m ^ (k + 1)),
              decodeDigits m (k + 1) a ⟨k, Nat.lt_succ_self k⟩ = finPairSnd (toP a) :=
            fun a => by dsimp only [decodeDigits, finPairSnd, toP]; rw [dif_neg (Nat.lt_irrefl k)]
          simp only [hdec_init, hdec_last] }⟩


private theorem matRep_ext {K G : Type} [Field K] {n d : Nat} {grp : FinGrp G n}
    {ρ₁ ρ₂ : MatRep K grp d} (h : ∀ g, ρ₁.mat g = ρ₂.mat g) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr; exact funext h

private theorem repIso_inv_add {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} (e : RepIso ρ₁ ρ₂) (u v : Vec K d₂) :
    e.invFun (vecAdd u v) = vecAdd (e.invFun u) (e.invFun v) :=
  (repIso_symm e).map_add u v

private theorem repIso_inv_smul {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} (e : RepIso ρ₁ ρ₂) (c : K) (v : Vec K d₂) :
    e.invFun (vecScale c v) = vecScale c (e.invFun v) :=
  (repIso_symm e).map_smul c v

private theorem repIso_inv_intertwine {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    {ρ₁ : MatRep K grp d₁} {ρ₂ : MatRep K grp d₂} (e : RepIso ρ₁ ρ₂) (g : G) (v : Vec K d₂) :
    e.invFun (matVec (ρ₂.mat g) v) = matVec (ρ₁.mat g) (e.invFun v) :=
  (repIso_symm e).intertwine g v

private theorem part1_wreath_prime {K N : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n p : Nat} (grpN : FinGrp N n) (hp : IsPrimeNat p)
    (hN : IsMGroup K grpN) :
    IsMGroup K (wreathGrp grpN (cyclicGrp p (Nat.le_trans (by decide) hp.1))) := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp.1
  have hp0 : 0 < p := hp1
  let grpC := cyclicGrp p hp1
  let grpW := wreathGrp grpN grpC
  intro d ρ hirr
  let bEmb : GrpHom (baseGrp grpN p) grpW :=
    { toFun := fun f => (f, grpC.one)
      map_one := rfl
      map_mul := fun f g => by
        dsimp only [grpW, wreathGrp, baseGrp]
        apply Prod.ext
        · funext x; dsimp only
          have h1 : grpC.mul (grpC.inv grpC.one) x = x := by rw [grp_inv_one, grpC.one_mul]
          rw [h1]
        · exact (grpC.mul_one grpC.one).symm }
  let ρB : MatRep K (baseGrp grpN p) d := pullbackRep bEmb ρ
  rcases exists_irred_subrep ρB hirr.1 with ⟨d₁, θ, ι, hθ_irr, hι_inj, hι_int⟩
  let genC : Fin p := ⟨1, hp.1⟩
  let σ : (Fin p → N) × Fin p := (fun _ => grpN.one, genC)
  have hσ_pow : ∀ k : Nat, grpPow grpW σ k = (fun _ => grpN.one, ⟨k % p, Nat.mod_lt k hp0⟩) := by
    intro k; induction k with
    | zero =>
      dsimp only [grpPow, grpW, wreathGrp, grpC, cyclicGrp]
      apply Prod.ext; · rfl
      · apply Fin.ext; exact (Nat.zero_mod p).symm
    | succ k ih =>
      dsimp only [grpPow]
      rw [ih]
      dsimp only [grpW, wreathGrp, σ, grpC, cyclicGrp]
      apply Prod.ext
      · funext x; exact grpN.one_mul grpN.one
      · apply Fin.ext; dsimp only [genC]; rw [Nat.add_mod_mod, Nat.add_comm]
  have hσ_p : grpPow grpW σ p = grpW.one := by
    rw [hσ_pow p]
    apply Prod.ext; · rfl
    · apply Fin.ext; exact Nat.mod_self p
  have hmul_b_σ : ∀ (f : Fin p → N) (r : Fin p),
      grpW.mul (f, grpC.one) (grpPow grpW σ r.1) = (f, r) := fun f r => by
    rw [hσ_pow r.1]
    dsimp only [grpW, wreathGrp]
    apply Prod.ext
    · funext x; exact grpN.mul_one (f x)
    · rw [grpC.one_mul]; apply Fin.ext; exact Nat.mod_eq_of_lt r.2
  let shiftBase : Nat → (Fin p → N) → (Fin p → N) := fun k f x =>
    f (grpC.mul ⟨k % p, Nat.mod_lt k hp0⟩ x)
  have hshift_comm : ∀ (k : Nat) (f : Fin p → N),
      grpW.mul (grpPow grpW σ k) (shiftBase k f, grpC.one) =
      grpW.mul (f, grpC.one) (grpPow grpW σ k) := fun k f => by
    rw [hσ_pow k]
    dsimp only [grpW, wreathGrp, shiftBase]
    apply Prod.ext
    · funext x; dsimp only
      rw [grpN.one_mul, grpN.mul_one, ← grpC.mul_assoc, grpC.mul_right_inv, grpC.one_mul]
    · rw [grpC.mul_one, grpC.one_mul]
  let θk : Nat → MatRep K (baseGrp grpN p) d₁ := fun k =>
    { mat := fun f => θ.mat (shiftBase k f)
      map_one := θ.map_one
      map_mul := fun f g => θ.map_mul (shiftBase k f) (shiftBase k g) }
  have hθk_irr : ∀ k, IsIrred (θk k) := fun k => by
    have hsurj : ∀ g : Fin p → N, ∃ f : Fin p → N, shiftBase k f = g := fun g =>
      ⟨fun x => g (grpC.mul (grpC.inv ⟨k % p, Nat.mod_lt k hp0⟩) x), by
        funext x; dsimp only [shiftBase]
        rw [← grpC.mul_assoc, grpC.mul_left_inv, grpC.one_mul]⟩
    refine ⟨hθ_irr.1, fun W hW => hθ_irr.2 W (fun g v hv => ?_)⟩
    rcases hsurj g with ⟨f, rfl⟩
    exact hW f v hv
  let ιk : Nat → LinMap K d₁ d := fun k =>
    { toFun := fun v => matVec (ρ.mat (grpPow grpW σ k)) (ι.toFun v)
      map_add := fun u v => by rw [ι.map_add, matVec_add]
      map_smul := fun c v => by rw [ι.map_smul, matVec_smul] }
  have hιk_inj : ∀ k, Function.Injective (ιk k).toFun := fun k u v h => by
    dsimp only [ιk] at h
    have h1 := congrArg (matVec (ρ.mat (grpW.inv (grpPow grpW σ k)))) h
    rw [← matVec_mul, ← matVec_mul, ← ρ.map_mul] at h1
    change matVec (ρ.mat (grpW.mul (grpW.inv (grpPow grpW σ k)) (grpPow grpW σ k))) (ι.toFun u) =
      matVec (ρ.mat (grpW.mul (grpW.inv (grpPow grpW σ k)) (grpPow grpW σ k))) (ι.toFun v) at h1
    rw [grpW.mul_left_inv, ρ.map_one, matVec_id, matVec_id] at h1
    exact hι_inj h1
  have hιk_int : ∀ k f v, (ιk k).toFun (matVec ((θk k).mat f) v) = matVec (ρB.mat f) ((ιk k).toFun v) := fun k f v => by
    dsimp only [ιk, θk, ρB, pullbackRep, bEmb]
    rw [hι_int (shiftBase k f) v]
    dsimp only [ρB, pullbackRep, bEmb]
    rw [← matVec_mul, ← matVec_mul, ← ρ.map_mul, ← ρ.map_mul, hshift_comm k f]
  have hθk_mod : ∀ k, θk k = θk (k % p) := fun k => by
    apply matRep_ext; intro f; dsimp only [θk]; congr 1
    funext x; dsimp only [shiftBase]; congr 2; exact Fin.ext (Nat.mod_mod k p).symm
  have hshift_add : ∀ a b f, shiftBase (a + b) f = shiftBase a (shiftBase b f) := fun a b f => by
    funext x; dsimp only [shiftBase]
    have h1 : grpC.mul ⟨(a + b) % p, Nat.mod_lt _ hp0⟩ x =
        grpC.mul ⟨b % p, Nat.mod_lt _ hp0⟩ (grpC.mul ⟨a % p, Nat.mod_lt _ hp0⟩ x) := by
      dsimp only [grpC, cyclicGrp]
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_left_comm b (a % p) x.1, Nat.mod_add_mod]
      congr 1; omega
    rw [h1]
  by_cases hfix : Nonempty (RepIso θ (θk 1))
  · -- Case 2: θ ≅ θk 1, so all coordinate irreps are isomorphic to a single ψ₀
    rcases hfix with ⟨eFix⟩
    rcases irred_baseGrp_uniform hK grpN p θ hθ_irr with ⟨ψs, hψ_irr, hψ_uniq, hψ_ex, hψ_kron⟩
    -- Show (ψs i).2 ≅ (ψs (i + 1)).2 for all i : Fin p
    have hstep_iso : ∀ i : Fin p, Nonempty (RepIso (ψs i).2 (ψs (grpC.mul genC i)).2) := by
      intro i
      rcases hψ_ex i with ⟨Li, ⟨v₀, hv₀⟩, hLi_int⟩
      -- Note: shiftBase 1 (coordEmbed i a) = coordEmbed (i - 1) a, or equivalently:
      -- eFix.invFun ∘ Li intertwines (ψs i).2 and (θk 1)|_i? Wait:
      -- θk 1 (coordEmbed (1 + i) a) = θ (shiftBase 1 (coordEmbed (1 + i) a)) = θ (coordEmbed i a)!
      -- Wait: let's check shiftBase 1 (coordEmbed (grpC.mul genC i) a) x = coordEmbed (1 + i) a (1 + x)
      -- = if 1 + x = 1 + i then a else 1 = if x = i then a else 1 = coordEmbed i a x!
      have hsh_coord : ∀ a, shiftBase 1 ((coordEmbed grpN (grpC.mul genC i)).toFun a) = (coordEmbed grpN i).toFun a := fun a => by
        funext x; dsimp only [shiftBase, coordEmbed]
        have h1mod : (⟨1 % p, Nat.mod_lt 1 hp0⟩ : Fin p) = genC := Fin.ext (Nat.mod_eq_of_lt hp.1)
        rw [h1mod]
        by_cases hxi : x = i
        · subst hxi; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hxi, if_neg (fun h => hxi (grp_mul_left_cancel grpC h))]
      -- Wait: Li maps (ψs i).2 → θ|_i = (θk 1)|_{1 + i}, and eFix.invFun maps θk 1 → θ!
      -- So eFix.invFun ∘ Li maps (ψs i).2 → θ|_{1 + i}!
      let Lnext : LinMap K (ψs i).1 d₁ :=
        { toFun := fun v => eFix.invFun (Li.toFun v)
          map_add := fun u v => by rw [Li.map_add]; exact (repIso_symm eFix).map_add _ _
          map_smul := fun c v => by rw [Li.map_smul]; exact (repIso_symm eFix).map_smul _ _ }
      have hLnext_ne : Lnext.toFun v₀ ≠ vecZero := fun h0 => hv₀ (by
        have h1 := congrArg eFix.toFun h0
        dsimp only [Lnext] at h1
        rw [eFix.right_inv] at h1
        have hz : eFix.toFun vecZero = vecZero := by
          have := eFix.map_smul 0 vecZero; simp only [vecScale_zero] at this; exact this
        rw [hz] at h1; exact h1)
      have hLnext_int : ∀ a v, Lnext.toFun (matVec ((ψs i).2.mat a) v) =
          matVec ((pullbackRep (coordEmbed grpN (grpC.mul genC i)) θ).mat a) (Lnext.toFun v) := fun a v => by
        dsimp only [Lnext, pullbackRep]
        rw [hLi_int a v]
        dsimp only [pullbackRep]
        rw [← hsh_coord a]
        exact (repIso_symm eFix).intertwine ((coordEmbed grpN (grpC.mul genC i)).toFun a) (Li.toFun v)
      exact hψ_uniq (grpC.mul genC i) (ψs i).2 (hψ_irr i) ⟨Lnext, ⟨v₀, hLnext_ne⟩, hLnext_int⟩
    have hall_iso0 : ∀ i : Fin p, Nonempty (RepIso (ψs i).2 (ψs ⟨0, hp0⟩).2) := by
      have hnat : ∀ k (hk : k < p), Nonempty (RepIso (ψs ⟨0, hp0⟩).2 (ψs ⟨k, hk⟩).2) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨repIso_refl _⟩
        | succ k ih =>
          intro hk
          rcases ih (Nat.lt_of_succ_lt hk) with ⟨e1⟩
          rcases hstep_iso ⟨k, Nat.lt_of_succ_lt hk⟩ with ⟨e2⟩
          have hadd : grpC.mul genC ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩ := by
            apply Fin.ext; dsimp only [grpC, cyclicGrp, genC]
            rw [Nat.add_comm, Nat.mod_eq_of_lt hk]
          rw [hadd] at e2
          exact ⟨repIso_trans e1 e2⟩
      intro i
      rcases hnat i.1 i.2 with ⟨e⟩
      exact ⟨repIso_symm e⟩
    -- Since grpN is an M-group, (ψs 0).2 is monomial: ≅ indRep H T_N χ
    rcases hN (ψs ⟨0, hp0⟩).1 (ψs ⟨0, hp0⟩).2 (hψ_irr ⟨0, hp0⟩) with ⟨H, m, T_N, χ, ρN, hρN, ⟨eN⟩⟩
    have hρN_eq : ρN = indRep H T_N χ := by
      cases ρN with
      | mk mat _ _ =>
        have hm : mat = (indRep H T_N χ).mat := funext hρN
        subst hm; rfl
    subst hρN_eq
    have hall_ind : ∀ i : Fin p, Nonempty (RepIso (ψs i).2 (indRep H T_N χ)) := fun i => by
      rcases hall_iso0 i with ⟨ei⟩
      exact ⟨repIso_trans ei eN⟩
    rcases hψ_kron m (indRep H T_N χ) hall_ind with ⟨eBase⟩
    -- Build W_H = H ≀ C_p ≤ grpW with transversal T_W of index m^p
    let W_H : Subgroup grpW :=
      { mem := fun g => ∀ x : Fin p, H.mem (g.1 x)
        one_mem := fun _ => H.one_mem
        mul_mem := fun a b ha hb x => H.mul_mem _ _ (ha x) (hb _)
        inv_mem := fun a ha x => H.inv_mem _ (ha _) }
    let T_W : Transversal W_H (m ^ p) :=
      { rep := fun idx => (fun x => T_N.rep (decodeDigits m p idx x), grpC.one)
        idx := fun g => encodeDigits m p (fun x => T_N.idx (g.1 x))
        sub := fun g => (fun x => T_N.sub (g.1 x), g.2)
        sub_mem := fun g x => T_N.sub_mem (g.1 x)
        decomp := fun g => by
          dsimp only [grpW, wreathGrp]
          apply Prod.ext
          · funext x; dsimp only
            rw [grp_inv_one, grpC.one_mul, decodeDigits_encodeDigits]
            exact T_N.decomp (g.1 x)
          · exact (grpC.one_mul g.2).symm
        unique := fun idx h hh => by
          dsimp only [grpW, wreathGrp]
          constructor
          · conv_rhs => rw [← encodeDigits_decodeDigits m p idx]
            congr 1; funext x
            rw [grp_inv_one, grpC.one_mul]
            exact (T_N.unique (decodeDigits m p idx x) (h.1 x) (hh x)).1
          · apply Prod.ext
            · funext x; dsimp only
              rw [grp_inv_one, grpC.one_mul]
              exact (T_N.unique (decodeDigits m p idx x) (h.1 x) (hh x)).2
            · exact grpC.one_mul h.2 }
    let mkChar : ∀ (ζ : K), ζ ^ p = 1 → LinearChar K W_H := fun ζ hζ =>
      { val := fun g => ζ ^ g.2.1 * finProd (fun x : Fin p => χ.val (g.1 x))
        val_one := by
          dsimp only [grpW, wreathGrp, grpC, cyclicGrp]
          rw [pow_zero, one_mul]
          have h1 : (fun _ : Fin p => χ.val grpN.one) = fun _ => 1 := funext (fun _ => χ.val_one)
          rw [h1]; exact finProd_one
        val_mul := fun a b ha hb => by
          dsimp only [grpW, wreathGrp]
          have hpow_mul : ζ ^ (grpC.mul a.2 b.2).1 = ζ ^ a.2.1 * ζ ^ b.2.1 := by
            dsimp only [grpC, cyclicGrp]
            have hdiv : a.2.1 + b.2.1 = p * ((a.2.1 + b.2.1) / p) + (a.2.1 + b.2.1) % p :=
              (Nat.div_add_mod (a.2.1 + b.2.1) p).symm
            have h1 : ζ ^ (a.2.1 + b.2.1) = ζ ^ ((a.2.1 + b.2.1) % p) := by
              conv_lhs => rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]
            rw [← h1, pow_add]
          rw [hpow_mul]
          have hprod_mul : finProd (fun x : Fin p => χ.val (grpN.mul (a.1 x) (b.1 (grpC.mul (grpC.inv a.2) x)))) =
              finProd (fun x : Fin p => χ.val (a.1 x)) * finProd (fun x : Fin p => χ.val (b.1 x)) := by
            have h1 : finProd (fun x : Fin p => χ.val (grpN.mul (a.1 x) (b.1 (grpC.mul (grpC.inv a.2) x)))) =
                finProd (fun x : Fin p => χ.val (a.1 x) * χ.val (b.1 (grpC.mul (grpC.inv a.2) x))) :=
              finProd_congr (fun x => χ.val_mul _ _ (ha x) (hb _))
            rw [h1, finProd_mul]
            congr 1
            exact finProd_bij (fun x => grpC.mul (grpC.inv a.2) x) (fun x => grpC.mul a.2 x)
              (fun x => by rw [← grpC.mul_assoc, grpC.mul_right_inv, grpC.one_mul])
              (fun x => by rw [← grpC.mul_assoc, grpC.mul_left_inv, grpC.one_mul])
              (fun x => χ.val (b.1 x))
          rw [hprod_mul]
          exact mul_mul_mul_comm _ _ _ _ }
    let χ₁ := mkChar 1 (one_pow p)
    let θext₁ : MatRep K grpW (m ^ p) := indRep W_H T_W χ₁
    -- On the base group B, θext₁|_B is literally iterKronConst (indRep H T_N χ) p!
    have hθext₁_B : ∀ f : Fin p → N, θext₁.mat (bEmb.toFun f) = (iterKronConst (indRep H T_N χ) p).mat f := by
      intro f; funext i j
      dsimp only [θext₁, indRep, indMat, T_W, χ₁, mkChar, iterKronConst, bEmb, grpW, wreathGrp]
      have h1 : ∀ x : Fin p, grpC.mul (grpC.inv grpC.one) x = x := fun x => by rw [grp_inv_one, grpC.one_mul]
      have h2 : grpC.mul grpC.one grpC.one = grpC.one := grpC.one_mul grpC.one
      simp only [h1, h2]
      by_cases hij : encodeDigits m p (fun x => T_N.idx (grpN.mul (f x) (T_N.rep (decodeDigits m p j x)))) = i
      · rw [if_pos hij]
        have hdec : ∀ x : Fin p, T_N.idx (grpN.mul (f x) (T_N.rep (decodeDigits m p j x))) = decodeDigits m p i x := fun x => by
          rw [← hij, decodeDigits_encodeDigits]
        have hone : (1 : K) ^ grpC.one.1 = 1 := one_pow _
        rw [hone, one_mul]
        apply finProd_congr; intro x
        rw [if_pos (hdec x)]
      · rw [if_neg hij]
        have hex : ∃ x : Fin p, T_N.idx (grpN.mul (f x) (T_N.rep (decodeDigits m p j x))) ≠ decodeDigits m p i x := by
          by_contra hall
          apply hij
          rw [← encodeDigits_decodeDigits m p i]
          congr 1; funext x; by_contra hne; exact hall ⟨x, hne⟩
        rcases hex with ⟨x₀, hx₀⟩
        have hzero_in : ∀ (l : List (Fin p)) (g : Fin p → K), x₀ ∈ l → g x₀ = 0 →
            l.foldl (fun acc x => acc * g x) 1 = 0 := by
          intro l g; induction l with
          | nil => intro h; exact False.elim (List.not_mem_nil h)
          | cons a as ih =>
            intro hin hg0; dsimp only [List.foldl]; rw [one_mul, foldl_mul_shift]
            rcases List.mem_cons.mp hin with rfl | h
            · rw [hg0, zero_mul]
            · rw [ih h hg0, mul_zero]
        symm
        apply hzero_in (List.finRange p) _ (List.mem_finRange x₀)
        exact if_neg hx₀
    -- Build the B-intertwiner space E = Hom_B(θext₁|_B, ρB) inside Vec K (d * m^p)
    let D := m ^ p
    let mapOfVec : Vec K (d * D) → LinMap K D d := fun u =>
      { toFun := fun x i => finSum (fun j => u (finPairIdx i j) * x j)
        map_add := fun x y => by
          funext i; dsimp only [vecAdd]; rw [← finSum_add]; apply finSum_congr; intro j; exact mul_add _ _ _
        map_smul := fun c x => by
          funext i; dsimp only [vecScale]; rw [← finSum_mul_left]; apply finSum_congr; intro j; exact mul_left_comm _ _ _ }
    let E : VecSubspace K (d * D) :=
      { mem := fun u => ∀ (f : Fin p → N) (x : Vec K D),
          (mapOfVec u).toFun (matVec (θext₁.mat (bEmb.toFun f)) x) = matVec (ρB.mat f) ((mapOfVec u).toFun x)
        zero_mem := fun f x => by
          have h0 : ∀ y, (mapOfVec vecZero).toFun y = vecZero := fun y => by
            funext a; dsimp only [mapOfVec, vecZero]
            rw [finSum_congr (fun j => zero_mul (y j))]; exact finSum_zero
          rw [h0, h0, matVec_zero]
        add_mem := fun u v hu hv f x => by
          have hadd : ∀ y, (mapOfVec (vecAdd u v)).toFun y = vecAdd ((mapOfVec u).toFun y) ((mapOfVec v).toFun y) :=
            fun y => by funext i; dsimp only [mapOfVec, vecAdd]; rw [← finSum_add]; apply finSum_congr; intro j; exact add_mul _ _ _
          rw [hadd, hadd, hu f x, hv f x, matVec_add]
        smul_mem := fun c u hu f x => by
          have hsm : ∀ y, (mapOfVec (vecScale c u)).toFun y = vecScale c ((mapOfVec u).toFun y) :=
            fun y => by funext i; dsimp only [mapOfVec, vecScale]; rw [← finSum_mul_left]; apply finSum_congr; intro j; exact mul_assoc _ _ _
          rw [hsm, hsm, hu f x, matVec_smul] }
    -- E is nonzero because ι ∘ eBase.invFun lies in E!
    let F₀_init : Vec K D → Vec K d := fun x => ι.toFun (eBase.invFun x)
    let u₀ : Vec K (d * D) := fun k => F₀_init (stdBasis (finPairSnd k)) (finPairFst k)
    have hu₀_map : ∀ x, (mapOfVec u₀).toFun x = F₀_init x := fun x => by
      let L0 : LinMap K D d :=
        { toFun := F₀_init
          map_add := fun a b => by dsimp only [F₀_init]; rw [repIso_inv_add, ι.map_add]
          map_smul := fun c a => by dsimp only [F₀_init]; rw [repIso_inv_smul, ι.map_smul] }
      have hx := vec_eq_linComb_stdBasis x
      have h1 : F₀_init x = linComb x (fun j => F₀_init (stdBasis j)) := by
        change L0.toFun x = _; conv_lhs => rw [hx]; exact linMap_linComb L0 x stdBasis
      rw [h1]; funext i; dsimp only [mapOfVec, u₀, linComb]
      apply finSum_congr; intro j; rw [finPairFst_idx, finPairSnd_idx, mul_comm]
    have hu₀_mem : E.mem u₀ := fun f x => by
      rw [hu₀_map, hu₀_map, hθext₁_B f]
      dsimp only [F₀_init]
      rw [repIso_inv_intertwine eBase f x, hι_int f (eBase.invFun x)]
    have hD_pos : 1 ≤ D := by
      have h1 : 1 ≤ d₁ := hθ_irr.1
      have h2 := repIso_dim_eq eBase
      change d₁ = D at h2; omega
    have hu₀_ne : u₀ ≠ vecZero := by
      intro h0
      have h1 : F₀_init (stdBasis ⟨0, hD_pos⟩) = vecZero := by
        funext i; have hi := congrFun h0 (finPairIdx i ⟨0, hD_pos⟩)
        dsimp only [u₀, vecZero] at hi; rw [finPairFst_idx, finPairSnd_idx] at hi; exact hi
      dsimp only [F₀_init] at h1
      rw [← linMap_zero ι] at h1
      have h2 := hι_inj h1
      have h3 := congrArg eBase.toFun h2
      rw [eBase.right_inv] at h3
      have hz : eBase.toFun vecZero = vecZero := by
        have := eBase.map_smul 0 vecZero; simp only [vecScale_zero] at this; exact this
      rw [hz] at h3
      exact one_ne_zero (α := K) (by simpa [stdBasis, vecZero] using congrFun h3 ⟨0, hD_pos⟩)
    -- Operator Top on Vec K (d * D): (Top u)(x) = ρ(σ) ((mapOfVec u)(θext₁(σ⁻¹) x))
    let Top : Mat K (d * D) := fun k₁ k₂ =>
      ρ.mat σ (finPairFst k₁) (finPairFst k₂) * θext₁.mat (grpW.inv σ) (finPairSnd k₂) (finPairSnd k₁)
    have hTop_map : ∀ u x, (mapOfVec (matVec Top u)).toFun x =
        matVec (ρ.mat σ) ((mapOfVec u).toFun (matVec (θext₁.mat (grpW.inv σ)) x)) := fun u x => by
      funext i; dsimp only [mapOfVec, matVec, Top]
      conv_lhs =>
        arg 1; ext j
        rw [← finSum_mul_right, finSum_prod_fn]
      rw [finSum_swap]
      conv_rhs =>
        arg 1; ext a
        rw [← finSum_mul_left]
      apply finSum_congr; intro a
      conv_rhs =>
        arg 1; ext b
        rw [← finSum_mul_left, ← finSum_mul_left]
      rw [finSum_swap]
      apply finSum_congr; intro j
      apply finSum_congr; intro b
      rw [finPairFst_idx, finPairSnd_idx, finPairFst_idx, finPairSnd_idx]
      rw [mul_assoc, mul_assoc, mul_left_comm (θext₁.mat (grpW.inv σ) j b) (u (finPairIdx a j))]
    have hTop_E : ∀ u, E.mem u → E.mem (matVec Top u) := fun u hu f x => by
      rw [hTop_map, hTop_map, ← matVec_mul, ← θext₁.map_mul]
      have h1 : grpW.mul σ (bEmb.toFun (shiftBase 1 f)) = grpW.mul (bEmb.toFun f) σ := by
        have h := hshift_comm 1 f; dsimp only [grpPow] at h; rw [grpW.mul_one] at h; exact h
      have hconj : grpW.mul (grpW.inv σ) (bEmb.toFun f) = grpW.mul (bEmb.toFun (shiftBase 1 f)) (grpW.inv σ) := by
        have h2 := congrArg (fun z => grpW.mul (grpW.inv σ) (grpW.mul z (grpW.inv σ))) h1
        simp only [grpW.mul_assoc] at h2
        rw [← grpW.mul_assoc (grpW.inv σ) σ, grpW.mul_left_inv, grpW.one_mul, grpW.mul_right_inv, grpW.mul_one] at h2
        exact h2.symm
      rw [hconj, θext₁.map_mul, matVec_mul, hu (shiftBase 1 f)]
      dsimp only [ρB, pullbackRep]
      rw [← matVec_mul, ← ρ.map_mul, h1, ρ.map_mul, matVec_mul]
    -- Find eigenvalue ζ and nonzero eigenvector uEig ∈ E of Top
    rcases exists_basis E with ⟨mE, es, _, hes_ind, hes_span⟩
    have hmE_pos : 1 ≤ mE := by
      by_contra h0
      have hm0 : mE = 0 := by omega
      subst hm0
      rcases (hes_span u₀).mp hu₀_mem with ⟨cs, hcs⟩
      apply hu₀_ne; rw [← hcs]; funext k; rfl
    have hcoord : ∀ j : Fin mE, ∃ cs : Vec K mE, linComb cs es = matVec Top (es j) := fun j =>
      (hes_span _).mp (hTop_E (es j) ((hes_span (es j)).mpr ⟨stdBasis j, linComb_stdBasis_coeff es j⟩))
    let Mtop : Mat K mE := fun i j => Classical.choose (hcoord j) i
    have hMtop : ∀ cs : Vec K mE, linComb (matVec Mtop cs) es = matVec Top (linComb cs es) := fun cs => by
      rw [matVec_linComb]
      have h1 : linComb cs (fun j => matVec Top (es j)) = linComb cs (fun j => linComb (fun i => Mtop i j) es) := by
        congr 1; funext j; exact (Classical.choose_spec (hcoord j)).symm
      rw [h1, linComb_comp]
      congr 1; funext i; dsimp only [matVec]; exact finSum_congr (fun j => mul_comm _ _)
    rcases hK.has_eigenvalue hmE_pos Mtop with ⟨ζ, cs0, hcs0_ne, hcs0_eig⟩
    let uEig := linComb cs0 es
    have huEig_mem : E.mem uEig := (hes_span uEig).mpr ⟨cs0, rfl⟩
    have huEig_ne : uEig ≠ vecZero := fun h0 => hcs0_ne (funext (hes_ind cs0 h0))
    have huEig_eig : matVec Top uEig = vecScale ζ uEig := by
      dsimp only [uEig]; rw [← hMtop cs0, hcs0_eig, linComb_smul]; rfl
    let F_eig := mapOfVec uEig
    have hFeig_ne : ∃ x : Vec K D, F_eig.toFun x ≠ vecZero := by
      by_contra hall
      apply huEig_ne; funext k
      have h1 : F_eig.toFun (stdBasis (finPairSnd k)) = vecZero := by
        by_contra hne; exact hall ⟨stdBasis (finPairSnd k), hne⟩
      have h2 := congrFun h1 (finPairFst k)
      dsimp only [F_eig, mapOfVec, vecZero] at h2 ⊢
      rw [finSum_single (finPairSnd k)] at h2
      · dsimp only [stdBasis] at h2; rw [if_pos rfl, mul_one, finPairIdx_fst_snd] at h2; exact h2
      · intro j hj; dsimp only [stdBasis]; rw [if_neg hj, mul_zero]
    have hFeig_σ : ∀ x, matVec (ρ.mat σ) (F_eig.toFun x) = vecScale ζ (F_eig.toFun (matVec (θext₁.mat σ) x)) := by
      intro x
      have h1 := congrFun (congrArg (fun u => (mapOfVec u).toFun (matVec (θext₁.mat σ) x)) huEig_eig)
      have h2 : (mapOfVec (matVec Top uEig)).toFun (matVec (θext₁.mat σ) x) =
          (mapOfVec (vecScale ζ uEig)).toFun (matVec (θext₁.mat σ) x) := funext h1
      rw [hTop_map, ← matVec_mul, ← θext₁.map_mul, grpW.mul_left_inv, θext₁.map_one, matVec_id] at h2
      have hsm : (mapOfVec (vecScale ζ uEig)).toFun (matVec (θext₁.mat σ) x) =
          vecScale ζ (F_eig.toFun (matVec (θext₁.mat σ) x)) := by
        funext i; dsimp only [mapOfVec, F_eig, vecScale]
        rw [← finSum_mul_left]; apply finSum_congr; intro j; exact mul_assoc _ _ _
      rw [hsm] at h2; exact h2
    -- Prove ζ^p = 1 by iterating hFeig_σ p times
    have hFeig_σpow : ∀ k x, matVec (ρ.mat (grpPow grpW σ k)) (F_eig.toFun x) =
        vecScale (ζ ^ k) (F_eig.toFun (matVec (θext₁.mat (grpPow grpW σ k)) x)) := by
      intro k; induction k with
      | zero => intro x; dsimp only [grpPow]; rw [ρ.map_one, θext₁.map_one, matVec_id, matVec_id, pow_zero, vecScale_one]
      | succ k ih =>
        intro x; dsimp only [grpPow]
        rw [ρ.map_mul, θext₁.map_mul, matVec_mul, matVec_mul, ih, matVec_smul, hFeig_σ, vecScale_mul,
          mul_comm (ζ ^ k) ζ, ← pow_succ']
    have hζp : ζ ^ p = 1 := by
      rcases hFeig_ne with ⟨x₀, hx₀⟩
      have h1 := hFeig_σpow p x₀
      rw [hσ_p, ρ.map_one, θext₁.map_one, matVec_id, matVec_id] at h1
      have hex : ∃ i, F_eig.toFun x₀ i ≠ 0 := by
        by_contra hall; apply hx₀; funext i; by_contra hne; exact hall ⟨i, hne⟩
      rcases hex with ⟨i, hi⟩
      have h2 := congrFun h1 i
      dsimp only [vecScale] at h2
      have h3 : (ζ ^ p - 1) * F_eig.toFun x₀ i = 0 := by rw [sub_mul, one_mul, ← h2, sub_self]
      rcases mul_eq_zero.mp h3 with hz | hz
      · exact sub_eq_zero.mp hz
      · exact False.elim (hi hz)
    let χζ := mkChar ζ hζp
    let θextζ : MatRep K grpW D := indRep W_H T_W χζ
    -- θextζ agrees with θext₁ on B, and scales by ζ on σ!
    have hθextζ_B : ∀ f : Fin p → N, θextζ.mat (bEmb.toFun f) = θext₁.mat (bEmb.toFun f) := fun f => by
      funext i j; dsimp only [θextζ, θext₁, indRep, indMat, T_W, χζ, χ₁, mkChar, bEmb, grpW, wreathGrp]
      have h2 : grpC.mul grpC.one grpC.one = grpC.one := grpC.one_mul grpC.one
      have h0 : grpC.one.1 = 0 := rfl
      simp only [h2, h0, pow_zero, one_mul]
    have hθextζ_σ : ∀ x, matVec (θextζ.mat σ) x = vecScale ζ (matVec (θext₁.mat σ) x) := fun x => by
      funext i; dsimp only [matVec, vecScale, θextζ, θext₁, indRep, indMat, T_W, χζ, χ₁, mkChar, σ, grpW, wreathGrp]
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      have h1 : grpC.mul genC grpC.one = genC := grpC.mul_one genC
      rw [h1]
      dsimp only [genC]
      split
      · rw [pow_one, one_pow, one_mul, mul_assoc]
      · rw [zero_mul, mul_zero]
    -- F_eig intertwines θextζ and ρ on all of grpW!
    have hFeig_int : ∀ g x, F_eig.toFun (matVec (θextζ.mat g) x) = matVec (ρ.mat g) (F_eig.toFun x) := by
      intro g x
      have hg : g = grpW.mul (bEmb.toFun g.1) (grpPow grpW σ g.2.1) := (hmul_b_σ g.1 g.2).symm
      have hpow : ∀ k y, F_eig.toFun (matVec (θextζ.mat (grpPow grpW σ k)) y) =
          matVec (ρ.mat (grpPow grpW σ k)) (F_eig.toFun y) := by
        intro k; induction k with
        | zero => intro y; dsimp only [grpPow]; rw [θextζ.map_one, ρ.map_one, matVec_id, matVec_id]
        | succ k ih =>
          intro y; dsimp only [grpPow]
          rw [θextζ.map_mul, ρ.map_mul, matVec_mul, matVec_mul, hθextζ_σ, F_eig.map_smul, ← hFeig_σ, ih]
      rw [hg, θextζ.map_mul, ρ.map_mul, matVec_mul, matVec_mul, hθextζ_B, huEig_mem g.1, hpow]; rfl
    -- θextζ is irreducible on grpW because its restriction to B is ≅ θ (irreducible)!
    have hθextζ_irr : IsIrred θextζ := by
      have hB_irr : IsIrred (iterKronConst (indRep H T_N χ) p) := repIso_irred eBase hθ_irr
      refine ⟨hB_irr.1, fun W hW => hB_irr.2 W (fun f v hv => ?_)⟩
      rw [← hθext₁_B f, ← hθextζ_B f]
      exact hW (bEmb.toFun f) v hv
    rcases schur_iso hθextζ_irr hirr F_eig hFeig_int hFeig_ne with ⟨eFinal⟩
    exact ⟨W_H, D, T_W, χζ, θextζ, fun _ => rfl, ⟨repIso_symm eFinal⟩⟩
  · -- Case 1: ¬ Nonempty (RepIso θ (θk 1)), so θk 0, ..., θk (p-1) are pairwise non-isomorphic!
    have hshift_iso : ∀ a b c : Nat, RepIso (θk a) (θk b) → RepIso (θk (a + c)) (θk (b + c)) := by
      intro a b c e
      exact
        { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
          map_add := e.map_add, map_smul := e.map_smul,
          intertwine := fun f v => by
            dsimp only [θk]
            rw [hshift_add a c f, hshift_add b c f]
            exact e.intertwine (shiftBase c f) v }
    have hnoniso_step : ∀ r : Nat, 1 ≤ r → r < p → ¬ Nonempty (RepIso θ (θk r)) := by
      intro r hr1 hrp ⟨er⟩
      have hpow_iso : ∀ t : Nat, Nonempty (RepIso θ (θk (t * r))) := by
        intro t; induction t with
        | zero =>
          have h0 : θk (0 * r) = θ := by
            apply matRep_ext; intro f; dsimp only [θk]; rw [Nat.zero_mul]; congr 1
            funext x; dsimp only [shiftBase]
            have h0' : (⟨0 % p, Nat.mod_lt 0 hp0⟩ : Fin p) = grpC.one := Fin.ext (Nat.zero_mod p)
            rw [h0', grpC.one_mul]
          rw [h0]; exact ⟨repIso_refl θ⟩
        | succ t ih =>
          rcases ih with ⟨et⟩
          have h1 : (t + 1) * r = r + t * r := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have h2 : RepIso (θk 0) (θk r) := by
            have h0 : θk 0 = θ := by
              apply matRep_ext; intro f; dsimp only [θk]; congr 1
              funext x; dsimp only [shiftBase]
              have h0' : (⟨0 % p, Nat.mod_lt 0 hp0⟩ : Fin p) = grpC.one := Fin.ext (Nat.zero_mod p)
              rw [h0', grpC.one_mul]
            rw [h0]; exact er
          have h3 := hshift_iso 0 r (t * r) h2
          rw [Nat.zero_add, ← h1] at h3
          exact ⟨repIso_trans et h3⟩
      -- Since p is prime and 1 ≤ r < p, grpPow grpC ⟨r, hrp⟩ has order p, hence hits ⟨1, hp.1⟩!
      have hord := prime_grp_order grpC hp ⟨r, hrp⟩ (fun h => by
        have hv : r = 0 := congrArg Fin.val h
        omega)
      have hpow_c : ∀ t : Nat, grpPow grpC ⟨r, hrp⟩ t = ⟨(t * r) % p, Nat.mod_lt _ hp0⟩ := by
        intro t; induction t with
        | zero => apply Fin.ext; dsimp only [grpPow, grpC, cyclicGrp]; rw [Nat.zero_mul, Nat.zero_mod]
        | succ t ih =>
          dsimp only [grpPow]; rw [ih]; apply Fin.ext; dsimp only [grpC, cyclicGrp]
          rw [Nat.add_mod_mod, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hinj_c : Function.Injective (fun t : Fin p => grpPow grpC ⟨r, hrp⟩ t.1) := by
        intro a b hab
        dsimp only at hab
        by_contra hne
        have hval : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
        · have hd : grpPow grpC ⟨r, hrp⟩ (b.1 - a.1) = grpC.one := by
            have h1 : b.1 = a.1 + (b.1 - a.1) := by omega
            rw [h1, grpPow_add] at hab
            exact (grp_mul_left_cancel grpC (by rw [grpC.mul_one]; exact hab)).symm
          exact hord.2 (b.1 - a.1) (by omega) (by have := b.2; omega) hd
        · have hd : grpPow grpC ⟨r, hrp⟩ (a.1 - b.1) = grpC.one := by
            have h1 : a.1 = b.1 + (a.1 - b.1) := by omega
            rw [h1, grpPow_add] at hab
            exact grp_mul_left_cancel grpC (by rw [grpC.mul_one]; exact hab)
          exact hord.2 (a.1 - b.1) (by omega) (by have := a.2; omega) hd
      rcases fin_inj_surj _ hinj_c genC with ⟨t, ht⟩
      dsimp only at ht
      rw [hpow_c t.1] at ht
      have hmod1 : (t.1 * r) % p = 1 := congrArg Fin.val ht
      rcases hpow_iso t.1 with ⟨et⟩
      rw [hθk_mod (t.1 * r), hmod1] at et
      exact hfix ⟨et⟩
    have hpair_noniso : ∀ j k : Fin p, j ≠ k → ¬ Nonempty (RepIso (θk j.1) (θk k.1)) := by
      intro j k hjk ⟨e⟩
      have h0 : θk 0 = θ := by
        apply matRep_ext; intro f; dsimp only [θk]; congr 1
        funext x; dsimp only [shiftBase]
        have h0' : (⟨0 % p, Nat.mod_lt 0 hp0⟩ : Fin p) = grpC.one := Fin.ext (Nat.zero_mod p)
        rw [h0', grpC.one_mul]
      have hval : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · have h1 := hshift_iso j.1 k.1 (p - j.1) e
        rw [Nat.add_sub_of_le (Nat.le_of_lt j.2), hθk_mod p, Nat.mod_self, h0] at h1
        have h2 : (k.1 + (p - j.1)) % p = k.1 - j.1 := by
          have : k.1 + (p - j.1) = p + (k.1 - j.1) := by have := k.2; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := k.2; omega)]
        rw [hθk_mod (k.1 + (p - j.1)), h2] at h1
        exact hnoniso_step (k.1 - j.1) (by omega) (by have := k.2; omega) ⟨h1⟩
      · have h1 := hshift_iso k.1 j.1 (p - k.1) (repIso_symm e)
        rw [Nat.add_sub_of_le (Nat.le_of_lt k.2), hθk_mod p, Nat.mod_self, h0] at h1
        have h2 : (j.1 + (p - k.1)) % p = j.1 - k.1 := by
          have : j.1 + (p - k.1) = p + (j.1 - k.1) := by have := j.2; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := j.2; omega)]
        rw [hθk_mod (j.1 + (p - k.1)), h2] at h1
        exact hnoniso_step (j.1 - k.1) (by omega) (by have := j.2; omega) ⟨h1⟩
    -- Direct sum of pairwise non-isomorphic irreps θk 0, ..., θk (m-1) inside ρB is injective!
    have hdirect : ∀ (m : Nat), m ≤ p → ∀ us : Fin m → Vec K d₁,
        (fun i => finSum (fun q : Fin m => (ιk q.1).toFun (us q) i)) = vecZero →
        ∀ q : Fin m, us q = vecZero := by
      intro m
      induction m with
      | zero => intro _ _ _ q; exact Fin.elim0 q
      | succ m ih =>
        intro hmp us hsum
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hm_lt : m < p := hmp
        have ih' := ih (Nat.le_of_lt hm_lt)
        have hlast_zero : us last = vecZero := by
          by_contra hne
          let K_sub : VecSubspace K d₁ :=
            { mem := fun u => ∃ vs : Fin m → Vec K d₁,
                (fun i => (ιk m).toFun u i + finSum (fun q : Fin m => (ιk q.1).toFun (vs q) i)) = vecZero
              zero_mem := ⟨fun _ => vecZero, by
                funext i; rw [linMap_zero]; dsimp only [vecZero]
                have h0 : finSum (fun q : Fin m => (ιk q.1).toFun vecZero i) = 0 := by
                  rw [finSum_congr (fun q => by rw [linMap_zero])]; exact finSum_zero
                rw [h0, add_zero]⟩
              add_mem := fun u₁ u₂ ⟨vs₁, h₁⟩ ⟨vs₂, h₂⟩ =>
                ⟨fun q => vecAdd (vs₁ q) (vs₂ q), by
                  funext i
                  have ha := congrFun h₁ i; have hb := congrFun h₂ i
                  dsimp only [vecZero] at ha hb ⊢
                  rw [(ιk m).map_add]; dsimp only [vecAdd]
                  have hadd : finSum (fun q : Fin m => (ιk q.1).toFun (vecAdd (vs₁ q) (vs₂ q)) i) =
                      finSum (fun q : Fin m => (ιk q.1).toFun (vs₁ q) i) +
                      finSum (fun q : Fin m => (ιk q.1).toFun (vs₂ q) i) := by
                    rw [← finSum_add]; apply finSum_congr; intro q; rw [(ιk q.1).map_add]; rfl
                  rw [hadd, add_add_add_comm, ha, hb, add_zero]⟩
              smul_mem := fun c u ⟨vs, hv⟩ =>
                ⟨fun q => vecScale c (vs q), by
                  funext i; have ha := congrFun hv i; dsimp only [vecZero] at ha ⊢
                  rw [(ιk m).map_smul]; dsimp only [vecScale]
                  have hsm : finSum (fun q : Fin m => (ιk q.1).toFun (vecScale c (vs q)) i) =
                      c * finSum (fun q : Fin m => (ιk q.1).toFun (vs q) i) := by
                    rw [← finSum_mul_left]; apply finSum_congr; intro q; rw [(ιk q.1).map_smul]; rfl
                  rw [hsm, ← mul_add, ha, mul_zero]⟩ }
          have hK_inv : IsGInvSubspace (θk m) K_sub := fun f u ⟨vs, hv⟩ =>
            ⟨fun q => matVec ((θk q.1).mat f) (vs q), by
              have h1 : (fun i => (ιk m).toFun (matVec ((θk m).mat f) u) i +
                  finSum (fun q : Fin m => (ιk q.1).toFun (matVec ((θk q.1).mat f) (vs q)) i)) =
                  matVec (ρB.mat f) (fun i => (ιk m).toFun u i + finSum (fun q : Fin m => (ιk q.1).toFun (vs q) i)) := by
                funext i; rw [hιk_int m f u]; dsimp only [matVec]
                have h2 : finSum (fun j => ρB.mat f i j * ((ιk m).toFun u j +
                      finSum (fun q : Fin m => (ιk q.1).toFun (vs q) j))) =
                    finSum (fun j => ρB.mat f i j * (ιk m).toFun u j) +
                    finSum (fun j => ρB.mat f i j * finSum (fun q : Fin m => (ιk q.1).toFun (vs q) j)) := by
                  rw [← finSum_add]; apply finSum_congr; intro j; exact mul_add _ _ _
                rw [h2]; congr 1
                conv_rhs => arg 1; ext j; rw [← finSum_mul_left]
                rw [finSum_swap]; apply finSum_congr; intro q
                rw [hιk_int q.1 f (vs q)]; rfl
              rw [h1, hv, matVec_zero]⟩
          have hu_mem : K_sub.mem (us last) := ⟨fun q => us ⟨q.1, Nat.lt_succ_of_lt q.2⟩, by
            funext i; have hi := congrFun hsum i; dsimp only [vecZero] at hi ⊢
            rw [finSum_snoc] at hi; rw [add_comm]; exact hi⟩
          rcases (hθk_irr m).2 K_sub hK_inv with h0 | htop
          · exact hne (h0 _ hu_mem)
          · let chosenVs : Vec K d₁ → Fin m → Vec K d₁ := fun u => Classical.choose (htop u)
            have hchosen : ∀ u, (fun i => (ιk m).toFun u i +
                finSum (fun q : Fin m => (ιk q.1).toFun (chosenVs u q) i)) = vecZero :=
              fun u => Classical.choose_spec (htop u)
            have huniq : ∀ (u : Vec K d₁) (vs : Fin m → Vec K d₁),
                (fun i => (ιk m).toFun u i + finSum (fun q : Fin m => (ιk q.1).toFun (vs q) i)) = vecZero →
                ∀ q, vs q = chosenVs u q := by
              intro u vs hvs q
              have hdiff : (fun i => finSum (fun r : Fin m => (ιk r.1).toFun (vecSub (vs r) (chosenVs u r)) i)) = vecZero := by
                funext i; have ha := congrFun hvs i; have hb := congrFun (hchosen u) i
                dsimp only [vecZero] at ha hb ⊢
                have hsub : finSum (fun r : Fin m => (ιk r.1).toFun (vecSub (vs r) (chosenVs u r)) i) =
                    finSum (fun r : Fin m => (ιk r.1).toFun (vs r) i) -
                    finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u r) i) := by
                  have : finSum (fun r : Fin m => (ιk r.1).toFun (vecSub (vs r) (chosenVs u r)) i) +
                      finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u r) i) =
                      finSum (fun r : Fin m => (ιk r.1).toFun (vs r) i) := by
                    rw [← finSum_add]; apply finSum_congr; intro r
                    rw [linMap_sub]; dsimp only [vecSub]; exact sub_add_cancel _ _
                  exact eq_sub_of_add_eq this
                rw [hsub]
                have h1 := eq_neg_of_add_eq_zero_right ha
                have h2 := eq_neg_of_add_eq_zero_right hb
                rw [h1, h2, sub_self]
              exact (vecSub_eq_zero_iff (vs q) (chosenVs u q)).mp (ih' _ hdiff q)
            -- Every coordinate map φ_q : θk m → θk q is a B-intertwiner, hence 0 by schur_iso + hpair_noniso!
            have hzero_q : ∀ q : Fin m, ∀ u : Vec K d₁, chosenVs u q = vecZero := by
              intro q
              let φ : LinMap K d₁ d₁ :=
                { toFun := fun u => chosenVs u q
                  map_add := fun u₁ u₂ => (huniq (vecAdd u₁ u₂) (fun r => vecAdd (chosenVs u₁ r) (chosenVs u₂ r)) (by
                    funext i; have ha := congrFun (hchosen u₁) i; have hb := congrFun (hchosen u₂) i
                    dsimp only [vecZero] at ha hb ⊢; rw [(ιk m).map_add]; dsimp only [vecAdd]
                    have hadd : finSum (fun r : Fin m => (ιk r.1).toFun (vecAdd (chosenVs u₁ r) (chosenVs u₂ r)) i) =
                        finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u₁ r) i) +
                        finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u₂ r) i) := by
                      rw [← finSum_add]; apply finSum_congr; intro r; rw [(ιk r.1).map_add]; rfl
                    rw [hadd, add_add_add_comm, ha, hb, add_zero]) q).symm
                  map_smul := fun c u => (huniq (vecScale c u) (fun r => vecScale c (chosenVs u r)) (by
                    funext i; have ha := congrFun (hchosen u) i; dsimp only [vecZero] at ha ⊢
                    rw [(ιk m).map_smul]; dsimp only [vecScale]
                    have hsm : finSum (fun r : Fin m => (ιk r.1).toFun (vecScale c (chosenVs u r)) i) =
                        c * finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u r) i) := by
                      rw [← finSum_mul_left]; apply finSum_congr; intro r; rw [(ιk r.1).map_smul]; rfl
                    rw [hsm, ← mul_add, ha, mul_zero]) q).symm }
              have hφ_int : ∀ f u, φ.toFun (matVec ((θk m).mat f) u) = matVec ((θk q.1).mat f) (φ.toFun u) := fun f u =>
                (huniq (matVec ((θk m).mat f) u) (fun r => matVec ((θk r.1).mat f) (chosenVs u r)) (by
                  have h1 : (fun i => (ιk m).toFun (matVec ((θk m).mat f) u) i +
                      finSum (fun r : Fin m => (ιk r.1).toFun (matVec ((θk r.1).mat f) (chosenVs u r)) i)) =
                      matVec (ρB.mat f) (fun i => (ιk m).toFun u i +
                        finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u r) i)) := by
                    funext i; rw [hιk_int m f u]; dsimp only [matVec]
                    have h2 : finSum (fun j => ρB.mat f i j * ((ιk m).toFun u j +
                          finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u r) j))) =
                        finSum (fun j => ρB.mat f i j * (ιk m).toFun u j) +
                        finSum (fun j => ρB.mat f i j * finSum (fun r : Fin m => (ιk r.1).toFun (chosenVs u r) j)) := by
                      rw [← finSum_add]; apply finSum_congr; intro j; exact mul_add _ _ _
                    rw [h2]; congr 1
                    conv_rhs => arg 1; ext j; rw [← finSum_mul_left]
                    rw [finSum_swap]; apply finSum_congr; intro r
                    rw [hιk_int r.1 f (chosenVs u r)]; rfl
                  rw [h1, hchosen u, matVec_zero]) q).symm
              intro u
              by_contra hnz
              have hne_mq : (⟨m, hm_lt⟩ : Fin p) ≠ ⟨q.1, Nat.lt_trans q.2 hm_lt⟩ := fun h => by
                have h1 : m = q.1 := congrArg Fin.val h
                have h2 : q.1 < m := q.2
                omega
              exact hpair_noniso ⟨m, hm_lt⟩ ⟨q.1, Nat.lt_trans q.2 hm_lt⟩ hne_mq
                (schur_iso (hθk_irr m) (hθk_irr q.1) φ hφ_int ⟨u, hnz⟩)
            have hιm0 : (ιk m).toFun (us last) = vecZero := by
              funext i
              have hi := congrFun (hchosen (us last)) i
              have h0 : finSum (fun q : Fin m => (ιk q.1).toFun (chosenVs (us last) q) i) = 0 := by
                rw [finSum_congr (fun q => by rw [hzero_q q, linMap_zero])]; exact finSum_zero
              rw [h0, add_zero] at hi; exact hi
            rw [← linMap_zero (ιk m)] at hιm0
            exact hne (hιk_inj m hιm0)
        intro q
        by_cases hq : q.1 < m
        · have hsum' : (fun i => finSum (fun r : Fin m => (ιk r.1).toFun (us ⟨r.1, Nat.lt_succ_of_lt r.2⟩) i)) = vecZero := by
            funext i; have hi := congrFun hsum i
            rw [finSum_snoc, hlast_zero, linMap_zero] at hi
            dsimp only [vecZero] at hi ⊢; rw [add_zero] at hi; exact hi
          exact ih' (fun r => us ⟨r.1, Nat.lt_succ_of_lt r.2⟩) hsum' ⟨q.1, hq⟩
        · have hq_eq : q = last := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp q.2) (Nat.not_lt.mp hq))
          rw [hq_eq]; exact hlast_zero
    -- Since baseGrp grpN p is an M-group, θ is monomial: θ ≅ indRep H_B T_B χ_B
    rcases baseGrp_mgroup hK grpN hN p d₁ θ hθ_irr with ⟨H_B, mB, T_B, χ_B, ρ_B, hρ_B, ⟨eB⟩⟩
    have hρB_eq : ρ_B = indRep H_B T_B χ_B := by
      cases ρ_B with
      | mk mat _ _ =>
        have hm : mat = (indRep H_B T_B χ_B).mat := funext hρ_B
        subst hm; rfl
    subst hρB_eq
    have hmB_pos : 1 ≤ mB := by rw [← repIso_dim_eq eB]; exact hθ_irr.1
    -- Build H_W ≤ grpW (image of H_B in B) and transversal T_W of index p * mB
    let H_W : Subgroup grpW :=
      { mem := fun g => g.2 = grpC.one ∧ H_B.mem g.1
        one_mem := ⟨rfl, H_B.one_mem⟩
        mul_mem := fun a b ⟨ha2, ha1⟩ ⟨hb2, hb1⟩ => by
          dsimp only [grpW, wreathGrp]
          refine ⟨by rw [ha2, hb2, grpC.one_mul], ?_⟩
          have h1 : (fun x => grpN.mul (a.1 x) (b.1 (grpC.mul (grpC.inv a.2) x))) =
              (baseGrp grpN p).mul a.1 b.1 := by
            funext x; rw [ha2, grp_inv_one, grpC.one_mul]; rfl
          rw [h1]; exact H_B.mul_mem _ _ ha1 hb1
        inv_mem := fun a ⟨ha2, ha1⟩ => by
          dsimp only [grpW, wreathGrp]
          refine ⟨by rw [ha2, grp_inv_one], ?_⟩
          have h1 : (fun x => grpN.inv (a.1 (grpC.mul a.2 x))) = (baseGrp grpN p).inv a.1 := by
            funext x; rw [ha2, grpC.one_mul]; rfl
          rw [h1]; exact H_B.inv_mem _ ha1 }
    let T_W : Transversal H_W (p * mB) :=
      { rep := fun idx => grpW.mul (grpPow grpW σ (finPairFst idx).1) (T_B.rep (finPairSnd idx), grpC.one)
        idx := fun g => finPairIdx g.2 (T_B.idx (shiftBase g.2.1 g.1))
        sub := fun g => (T_B.sub (shiftBase g.2.1 g.1), grpC.one)
        sub_mem := fun g => ⟨rfl, T_B.sub_mem _⟩
        decomp := fun g => by
          rw [finPairFst_idx, finPairSnd_idx, grpW.mul_assoc]
          have hb : grpW.mul (T_B.rep (T_B.idx (shiftBase g.2.1 g.1)), grpC.one)
              (T_B.sub (shiftBase g.2.1 g.1), grpC.one) = (shiftBase g.2.1 g.1, grpC.one) := by
            rw [← bEmb.map_mul (T_B.rep (T_B.idx (shiftBase g.2.1 g.1))) (T_B.sub (shiftBase g.2.1 g.1)),
              ← T_B.decomp (shiftBase g.2.1 g.1)]
          rw [hb, hshift_comm g.2.1 g.1, hmul_b_σ g.1 g.2]
        unique := fun idx h ⟨hh2, hh1⟩ => by
          have hmul : grpW.mul (grpW.mul (grpPow grpW σ (finPairFst idx).1) (T_B.rep (finPairSnd idx), grpC.one)) h =
              grpW.mul (grpPow grpW σ (finPairFst idx).1) ((baseGrp grpN p).mul (T_B.rep (finPairSnd idx)) h.1, grpC.one) := by
            rw [grpW.mul_assoc]
            congr 1
            have hh_eq : h = (h.1, grpC.one) := Prod.ext rfl hh2
            conv_lhs => rw [hh_eq]
            exact (bEmb.map_mul (T_B.rep (finPairSnd idx)) h.1).symm
          rw [hmul]
          have h2 : grpW.mul (grpPow grpW σ (finPairFst idx).1) ((baseGrp grpN p).mul (T_B.rep (finPairSnd idx)) h.1, grpC.one) =
              (fun x => ((baseGrp grpN p).mul (T_B.rep (finPairSnd idx)) h.1) (grpC.mul (grpC.inv (finPairFst idx)) x),
               finPairFst idx) := by
            rw [hσ_pow (finPairFst idx).1]
            dsimp only [grpW, wreathGrp]
            apply Prod.ext
            · funext x; dsimp only
              have hm : (⟨(finPairFst idx).1 % p, Nat.mod_lt _ hp0⟩ : Fin p) = finPairFst idx :=
                Fin.ext (Nat.mod_eq_of_lt (finPairFst idx).2)
              rw [hm, grpN.one_mul]
            · rw [grpC.mul_one]; exact Fin.ext (Nat.mod_eq_of_lt (finPairFst idx).2)
          rw [h2]
          have hsh : shiftBase (finPairFst idx).1
              (fun x => ((baseGrp grpN p).mul (T_B.rep (finPairSnd idx)) h.1) (grpC.mul (grpC.inv (finPairFst idx)) x)) =
              (baseGrp grpN p).mul (T_B.rep (finPairSnd idx)) h.1 := by
            funext x; dsimp only [shiftBase]
            have hm : (⟨(finPairFst idx).1 % p, Nat.mod_lt _ hp0⟩ : Fin p) = finPairFst idx :=
              Fin.ext (Nat.mod_eq_of_lt (finPairFst idx).2)
            rw [hm, ← grpC.mul_assoc, grpC.mul_left_inv, grpC.one_mul]
          have hu := T_B.unique (finPairSnd idx) h.1 hh1
          constructor
          · dsimp only; rw [hsh, hu.1, finPairIdx_fst_snd]
          · dsimp only; rw [hsh, hu.2]; exact Prod.ext rfl hh2.symm }
    let χ_W : LinearChar K H_W :=
      { val := fun g => χ_B.val g.1
        val_one := χ_B.val_one
        val_mul := fun a b ⟨ha2, ha1⟩ ⟨_, hb1⟩ => by
          dsimp only [grpW, wreathGrp]
          have h1 : (fun x => grpN.mul (a.1 x) (b.1 (grpC.mul (grpC.inv a.2) x))) =
              (baseGrp grpN p).mul a.1 b.1 := by
            funext x; rw [ha2, grp_inv_one, grpC.one_mul]; rfl
          rw [h1]; exact χ_B.val_mul a.1 b.1 ha1 hb1 }
    -- Map F : Vec K (p * mB) → Vec K d sending w ↦ ∑_k ιk k (eB.invFun (w(k, ·)))
    let F : LinMap K (p * mB) d :=
      { toFun := fun w i => finSum (fun k : Fin p => (ιk k.1).toFun (eB.invFun (fun j => w (finPairIdx k j))) i)
        map_add := fun w₁ w₂ => by
          funext i; dsimp only [vecAdd]; rw [← finSum_add]; apply finSum_congr; intro k
          have h : (fun j => w₁ (finPairIdx k j) + w₂ (finPairIdx k j)) =
              vecAdd (fun j => w₁ (finPairIdx k j)) (fun j => w₂ (finPairIdx k j)) := rfl
          rw [h, repIso_inv_add, (ιk k.1).map_add]; rfl
        map_smul := fun c w => by
          funext i; dsimp only [vecScale]; rw [← finSum_mul_left]; apply finSum_congr; intro k
          have h : (fun j => c * w (finPairIdx k j)) = vecScale c (fun j => w (finPairIdx k j)) := rfl
          rw [h, repIso_inv_smul, (ιk k.1).map_smul]; rfl }
    have hF_inj : Function.Injective F.toFun := by
      intro w₁ w₂ h
      have hdiff : F.toFun (vecSub w₁ w₂) = vecZero := by rw [linMap_sub, h, vecSub_self]
      have h0 := hdirect p (Nat.le_refl p) (fun k => eB.invFun (fun j => vecSub w₁ w₂ (finPairIdx k j))) hdiff
      apply (vecSub_eq_zero_iff w₁ w₂).mp
      funext idx
      have hk := congrArg eB.toFun (h0 (finPairFst idx))
      rw [eB.right_inv] at hk
      have hz : eB.toFun vecZero = vecZero := by
        have := eB.map_smul 0 vecZero; simp only [vecScale_zero] at this; exact this
      rw [hz] at hk
      have hj := congrFun hk (finPairSnd idx)
      rw [finPairIdx_fst_snd] at hj; exact hj
    -- Check F intertwines indRep H_W T_W χ_W and ρ on stdBasis idx!
    have hF_std : ∀ idx : Fin (p * mB), F.toFun (stdBasis idx) =
        (ιk (finPairFst idx).1).toFun (eB.invFun (stdBasis (finPairSnd idx))) := fun idx => by
      funext i; dsimp only [F]
      rw [finSum_single (finPairFst idx)]
      · congr 2; funext j; dsimp only [stdBasis]
        by_cases hj : j = finPairSnd idx
        · subst hj; rw [finPairIdx_fst_snd, if_pos rfl, if_pos rfl]
        · rw [if_neg hj, if_neg (fun h => hj (by
            have := congrArg finPairSnd h; rw [finPairSnd_idx] at this; exact this))]
      · intro k hk
        have hz : (fun j : Fin mB => stdBasis (K := K) idx (finPairIdx k j)) = vecZero := by
          funext j; dsimp only [stdBasis, vecZero]
          rw [if_neg (fun h => hk (by
            have := congrArg finPairFst h; rw [finPairFst_idx] at this; exact this))]
        rw [hz]
        have hz2 : eB.invFun vecZero = vecZero := by
          have := (repIso_symm eB).map_smul 0 vecZero
          change eB.invFun (vecScale 0 vecZero) = vecScale 0 (eB.invFun vecZero) at this
          simp only [vecScale_zero] at this; exact this
        rw [hz2, linMap_zero]; rfl
    have hF_int : ∀ g w, F.toFun (matVec ((indRep H_W T_W χ_W).mat g) w) = matVec (ρ.mat g) (F.toFun w) := by
      intro g w
      have hw := vec_eq_linComb_stdBasis w
      conv_lhs => rw [hw, matVec_linComb, linMap_linComb]
      conv_rhs => rw [hw, linMap_linComb, matVec_linComb]
      congr 1; funext idx
      rw [indRep_stdBasis, F.map_smul, hF_std, hF_std]
      -- Compute g * T_W.rep idx = T_W.rep (T_W.idx (g * T_W.rep idx)) * T_W.sub (g * T_W.rep idx)
      let g' := grpW.mul g (T_W.rep idx)
      let k₀ := finPairFst idx
      let j₀ := finPairSnd idx
      let k₁ := finPairFst (T_W.idx g')
      let j₁ := finPairSnd (T_W.idx g')
      let s_B := (T_W.sub g').1
      have hs_mem : H_B.mem s_B := (T_W.sub_mem g').2
      have hdecomp_g' : g' = grpW.mul (grpPow grpW σ k₁.1) ((baseGrp grpN p).mul (T_B.rep j₁) s_B, grpC.one) := by
        have hd := T_W.decomp g'
        rw [hd]
        dsimp only [T_W]
        rw [grpW.mul_assoc]
        congr 1
        exact (bEmb.map_mul (T_B.rep j₁) s_B).symm
      -- Key: for any f : Fin p → N, (indRep H_B T_B χ_B).mat (T_B.rep j₁ * s_B * (T_B.rep j₀)⁻¹) maps stdBasis j₀ to χ_B(s_B) • stdBasis j₁!
      let bElem : Fin p → N := (baseGrp grpN p).mul ((baseGrp grpN p).mul (T_B.rep j₁) s_B) ((baseGrp grpN p).inv (T_B.rep j₀))
      have hbElem_act : matVec ((indRep H_B T_B χ_B).mat bElem) (stdBasis j₀) =
          vecScale (χ_B.val s_B) (stdBasis j₁) := by
        rw [indRep_stdBasis]
        have hmul : (baseGrp grpN p).mul bElem (T_B.rep j₀) = (baseGrp grpN p).mul (T_B.rep j₁) s_B := by
          dsimp only [bElem]
          rw [(baseGrp grpN p).mul_assoc, (baseGrp grpN p).mul_left_inv, (baseGrp grpN p).mul_one]
        rw [hmul]
        have hu := T_B.unique j₁ s_B hs_mem
        rw [hu.1, hu.2]
      -- And in grpW: g * σ^{k₀} = σ^{k₁} * (bElem, 0)!
      have hgrp_rel : grpW.mul g (grpPow grpW σ k₀.1) = grpW.mul (grpPow grpW σ k₁.1) (bEmb.toFun bElem) := by
        have h1 : grpW.mul (grpW.mul g (grpPow grpW σ k₀.1)) (bEmb.toFun (T_B.rep j₀)) = g' := grpW.mul_assoc _ _ _
        have h2 : grpW.mul (grpW.mul (grpPow grpW σ k₁.1) (bEmb.toFun bElem)) (bEmb.toFun (T_B.rep j₀)) = g' := by
          rw [grpW.mul_assoc, ← bEmb.map_mul]
          have hmul : (baseGrp grpN p).mul bElem (T_B.rep j₀) = (baseGrp grpN p).mul (T_B.rep j₁) s_B := by
            dsimp only [bElem]
            rw [(baseGrp grpN p).mul_assoc, (baseGrp grpN p).mul_left_inv, (baseGrp grpN p).mul_one]
          rw [hmul]; exact hdecomp_g'.symm
        exact grp_mul_right_cancel grpW (h1.trans h2.symm)
      -- Now compare both sides!
      dsimp only [ιk, χ_W]
      change vecScale (χ_B.val s_B) (matVec (ρ.mat (grpPow grpW σ k₁.1)) (ι.toFun (eB.invFun (stdBasis j₁)))) =
        matVec (ρ.mat g) (matVec (ρ.mat (grpPow grpW σ k₀.1)) (ι.toFun (eB.invFun (stdBasis j₀))))
      rw [← matVec_mul, ← ρ.map_mul, hgrp_rel, ρ.map_mul, matVec_mul]
      have h3 : matVec (ρ.mat (bEmb.toFun bElem)) (ι.toFun (eB.invFun (stdBasis j₀))) =
          ι.toFun (eB.invFun (vecScale (χ_B.val s_B) (stdBasis j₁))) := by
        rw [← hbElem_act, repIso_inv_intertwine eB bElem (stdBasis j₀), hι_int bElem]
        rfl
      rw [h3, repIso_inv_smul, ι.map_smul, matVec_smul]
    -- Image of F is nonzero and G'-invariant, hence F is surjective by hirr!
    let imF : VecSubspace K d :=
      { mem := fun y => ∃ w, F.toFun w = y
        zero_mem := ⟨vecZero, linMap_zero F⟩
        add_mem := fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨vecAdd w₁ w₂, by rw [F.map_add, h₁, h₂]⟩
        smul_mem := fun c _ ⟨w, hw⟩ => ⟨vecScale c w, by rw [F.map_smul, hw]⟩ }
    have himF_inv : IsGInvSubspace ρ imF := fun g _ ⟨w, hw⟩ =>
      ⟨matVec ((indRep H_W T_W χ_W).mat g) w, by rw [hF_int, hw]⟩
    have hF_surj : Function.Surjective F.toFun := by
      rcases hirr.2 imF himF_inv with h0 | htop
      · have hne : (stdBasis (K := K) (finPairIdx ⟨0, hp0⟩ ⟨0, hmB_pos⟩) : Vec K (p * mB)) ≠ vecZero := fun hz =>
          one_ne_zero (α := K) (by simpa [stdBasis, vecZero] using congrFun hz (finPairIdx ⟨0, hp0⟩ ⟨0, hmB_pos⟩))
        have h1 := h0 _ ⟨stdBasis (finPairIdx ⟨0, hp0⟩ ⟨0, hmB_pos⟩), rfl⟩
        rw [← linMap_zero F] at h1
        exact False.elim (hne (hF_inj h1))
      · exact htop
    let invF : Vec K d → Vec K (p * mB) := fun y => Classical.choose (hF_surj y)
    have hright : ∀ y, F.toFun (invF y) = y := fun y => Classical.choose_spec (hF_surj y)
    have hleft : ∀ w, invF (F.toFun w) = w := fun w => hF_inj (hright (F.toFun w))
    have eFinal : RepIso (indRep H_W T_W χ_W) ρ :=
      { toFun := F.toFun, invFun := invF, left_inv := hleft, right_inv := hright,
        map_add := F.map_add, map_smul := F.map_smul, intertwine := hF_int }
    exact ⟨H_W, p * mB, T_W, χ_W, indRep H_W T_W χ_W, fun _ => rfl, ⟨repIso_symm eFinal⟩⟩

-- ============================================================================
-- Section 5: Part 2 — Kaloujnine-Krasner and Constructive Dade Embedding
-- ============================================================================

private theorem kaloujnine_krasner {N G Q : Type} {n g q : Nat}
    (grpN : FinGrp N n) (grpG : FinGrp G g) (grpQ : FinGrp Q q)
    (ι : GrpHom grpN grpG) (π : GrpHom grpG grpQ)
    (hex : IsShortExact grpN grpG grpQ ι π) :
    ∃ f : GrpHom grpG (wreathGrp grpN grpQ), IsGrpEmbed f := by
  rcases hex with ⟨hι_inj, hπ_surj, hker⟩
  classical
  -- Choose section s : Q → G of π with s grpQ.one = grpG.one
  let s : Q → G := fun y => if y = grpQ.one then grpG.one else Classical.choose (hπ_surj y)
  have hs_one : s grpQ.one = grpG.one := if_pos rfl
  have hs_sec : ∀ y : Q, π.toFun (s y) = y := fun y => by
    dsimp only [s]
    by_cases hy : y = grpQ.one
    · subst hy; rw [if_pos rfl, π.map_one]
    · rw [if_neg hy]; exact Classical.choose_spec (hπ_surj y)
  have hcoc_ex : ∀ (x : G) (y : Q),
      ∃ a : N, ι.toFun a = grpG.mul (grpG.inv (s y)) (grpG.mul x (s (grpQ.mul (grpQ.inv (π.toFun x)) y))) := by
    intro x y
    apply (hker _).mp
    rw [π.map_mul, grpHom_inv, π.map_mul, hs_sec, hs_sec, ← grpQ.mul_assoc (π.toFun x),
      grpQ.mul_right_inv, grpQ.one_mul, grpQ.mul_left_inv]
  let coc : G → Q → N := fun x y => Classical.choose (hcoc_ex x y)
  have hcoc_spec : ∀ (x : G) (y : Q),
      ι.toFun (coc x y) = grpG.mul (grpG.inv (s y)) (grpG.mul x (s (grpQ.mul (grpQ.inv (π.toFun x)) y))) :=
    fun x y => Classical.choose_spec (hcoc_ex x y)
  let f : GrpHom grpG (wreathGrp grpN grpQ) :=
    { toFun := fun x => (coc x, π.toFun x)
      map_one := by
        dsimp only [wreathGrp]
        apply Prod.ext
        · funext y
          apply hι_inj
          rw [hcoc_spec grpG.one y, ι.map_one, π.map_one, grp_inv_one, grpQ.one_mul, grpG.one_mul, grpG.mul_left_inv]
        · exact π.map_one
      map_mul := fun x₁ x₂ => by
        dsimp only [wreathGrp]
        apply Prod.ext
        · funext y
          apply hι_inj
          rw [ι.map_mul, hcoc_spec (grpG.mul x₁ x₂) y, hcoc_spec x₁ y,
            hcoc_spec x₂ (grpQ.mul (grpQ.inv (π.toFun x₁)) y)]
          rw [π.map_mul, grp_inv_mul, grpQ.mul_assoc]
          simp only [grpG.mul_assoc]
          congr 1; congr 1
          rw [← grpG.mul_assoc (s (grpQ.mul (grpQ.inv (π.toFun x₁)) y)), grpG.mul_right_inv, grpG.one_mul]
        · exact π.map_mul x₁ x₂ }
  refine ⟨f, fun x₁ x₂ hf => ?_⟩
  have hπ_eq : π.toFun x₁ = π.toFun x₂ := congrArg Prod.snd hf
  have hcoc_eq : coc x₁ (π.toFun x₁) = coc x₂ (π.toFun x₁) := congrFun (congrArg Prod.fst hf) (π.toFun x₁)
  have h1 := congrArg ι.toFun hcoc_eq
  rw [hcoc_spec x₁ (π.toFun x₁), hcoc_spec x₂ (π.toFun x₁), ← hπ_eq, grpQ.mul_left_inv, hs_one,
    grpG.mul_one, grpG.mul_one] at h1
  exact grp_mul_left_cancel grpG h1

private def wreathMapLeft {N M Q : Type} {n m q : Nat}
    {grpN : FinGrp N n} {grpM : FinGrp M m} (grpQ : FinGrp Q q)
    (e : GrpHom grpN grpM) :
    GrpHom (wreathGrp grpN grpQ) (wreathGrp grpM grpQ) where
  toFun p := (fun x => e.toFun (p.1 x), p.2)
  map_one := Prod.ext (funext (fun _ => e.map_one)) rfl
  map_mul a b := Prod.ext (funext (fun x => e.map_mul (a.1 x) (b.1 (grpQ.mul (grpQ.inv a.2) x)))) rfl

private theorem wreathMapLeft_embed {N M Q : Type} {n m q : Nat}
    {grpN : FinGrp N n} {grpM : FinGrp M m} (grpQ : FinGrp Q q)
    (e : GrpHom grpN grpM) (he : IsGrpEmbed e) :
    IsGrpEmbed (wreathMapLeft grpQ e) := by
  intro a b hab
  dsimp only [wreathMapLeft] at hab
  apply Prod.ext
  · funext x; exact he (congrFun (Prod.mk.inj hab).1 x)
  · exact (Prod.mk.inj hab).2

private theorem dadeOrder_append_singleton (base : Nat) (ps : List Nat) (p : Nat) :
    dadeOrder base (ps ++ [p]) = (dadeOrder base ps) ^ p * p := by
  induction ps generalizing base with
  | nil => rfl
  | cons q qs ih =>
    change dadeOrder (base ^ q * q) (qs ++ [p]) = (dadeOrder (base ^ q * q) qs) ^ p * p
    exact ih (base ^ q * q)

private theorem dade_embed_over {K N G : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {n g : Nat} (grpN : FinGrp N n) (grpG : FinGrp G g) (ps : List Nat)
    (hN : IsMGroup K grpN) (hser : HasPrimeSeriesOver grpN grpG ps) :
    ∃ (M : Type) (grpM : FinGrp M (dadeOrder n ps)) (f : GrpHom grpG grpM),
      IsMGroup K grpM ∧ IsGrpEmbed f := by
  induction hser with
  | base =>
    exact ⟨N, grpN, { toFun := id, map_one := rfl, map_mul := fun _ _ => rfl }, hN, fun _ _ h => h⟩
  | @step M₀ G₀ m₀ g₀ p grpM₀ grpG₀ hp ps hser' hex ih =>
    rcases ih with ⟨M₁, grpM₁, f₁, hM₁, hf₁⟩
    rcases hex with ⟨ι, π, hse⟩
    have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp.1
    let grpC := cyclicGrp p hp1
    rcases kaloujnine_krasner grpM₀ grpG₀ grpC ι π hse with ⟨kk, hkk⟩
    let wMap := wreathMapLeft grpC f₁
    have hwMap : IsGrpEmbed wMap := wreathMapLeft_embed grpC f₁ hf₁
    let fComp := grpHomComp wMap kk
    have hfComp : IsGrpEmbed fComp := grpHomComp_embed hwMap hkk
    have hW_mgroup : IsMGroup K (wreathGrp grpM₁ grpC) := part1_wreath_prime hK grpM₁ hp hM₁
    rw [dadeOrder_append_singleton]
    exact ⟨(Fin p → M₁) × Fin p, wreathGrp grpM₁ grpC, fComp, hW_mgroup, hfComp⟩

private theorem dade_embed {K G : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {g : Nat} (grpG : FinGrp G g) (ps : List Nat)
    (hser : HasPrimeSeries grpG ps) :
    ∃ (M : Type) (grpM : FinGrp M (dadeOrder 1 ps)) (f : GrpHom grpG grpM),
      IsMGroup K grpM ∧ IsGrpEmbed f := by
  have h1 : IsMGroup K (cyclicGrp 1 (Nat.le_refl 1)) :=
    part1_abelian hK (cyclicGrp 1 (Nat.le_refl 1)) (fun a b => by
      apply Fin.ext; dsimp only [cyclicGrp]; rw [Nat.add_comm])
  exact dade_embed_over hK (cyclicGrp 1 (Nat.le_refl 1)) grpG ps h1 hser


-- ============================================================================
-- Section 6: Part 3 — Concrete SL(2,3) Analysis
-- ============================================================================

-- 6.1: Explicit Q_8 = Fin 2 × Fin 4 (sign ±1, basis {1, i, j, k}) and C_3 action

private def q8Xor (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 1 => ⟨2, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def q8Sign (a b : Fin 4) : Fin 2 :=
  match a.1, b.1 with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, 1 => ⟨1, by decide⟩
  | 1, 2 => ⟨0, by decide⟩
  | 1, 3 => ⟨1, by decide⟩
  | 2, 1 => ⟨1, by decide⟩
  | 2, 2 => ⟨1, by decide⟩
  | 2, 3 => ⟨0, by decide⟩
  | 3, 1 => ⟨0, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨1, by decide⟩

private def fin2Add (a b : Fin 2) : Fin 2 := ⟨(a.1 + b.1) % 2, Nat.mod_lt _ (by decide)⟩

private theorem fin2Add_assoc : ∀ a b c : Fin 2, fin2Add (fin2Add a b) c = fin2Add a (fin2Add b c) := by
  decide

private theorem fin2Add_comm : ∀ a b : Fin 2, fin2Add a b = fin2Add b a := by
  decide

private theorem fin2Add_zero : ∀ a : Fin 2, fin2Add a ⟨0, by decide⟩ = a := by
  decide

private theorem zero_fin2Add : ∀ a : Fin 2, fin2Add ⟨0, by decide⟩ a = a := by
  decide

private theorem fin2Add_self : ∀ a : Fin 2, fin2Add a a = ⟨0, by decide⟩ := by
  decide

private theorem fin2Add_triple : ∀ a : Fin 2, fin2Add (fin2Add a a) a = a := by
  decide

private theorem q8Xor_assoc : ∀ a b c : Fin 4, q8Xor (q8Xor a b) c = q8Xor a (q8Xor b c) := by
  decide

private theorem q8Sign_cocycle : ∀ a b c : Fin 4,
    fin2Add (q8Sign a b) (q8Sign (q8Xor a b) c) =
    fin2Add (q8Sign b c) (q8Sign a (q8Xor b c)) := by
  decide

private def q8Grp : FinGrp (Fin 2 × Fin 4) 8 where
  one := (⟨0, by decide⟩, ⟨0, by decide⟩)
  mul x y := (fin2Add (fin2Add x.1 y.1) (q8Sign x.2 y.2), q8Xor x.2 y.2)
  inv x := (fin2Add x.1 (q8Sign x.2 x.2), x.2)
  mul_assoc x y z := by
    have hall : ∀ (sx sy sz : Fin 2) (bx by_ bz : Fin 4),
        (fin2Add (fin2Add (fin2Add (fin2Add sx sy) (q8Sign bx by_)) sz) (q8Sign (q8Xor bx by_) bz),
         q8Xor (q8Xor bx by_) bz) =
        (fin2Add (fin2Add sx (fin2Add (fin2Add sy sz) (q8Sign by_ bz))) (q8Sign bx (q8Xor by_ bz)),
         q8Xor bx (q8Xor by_ bz)) := by decide
    exact hall x.1 y.1 z.1 x.2 y.2 z.2
  one_mul x := by
    have hall : ∀ (sx : Fin 2) (bx : Fin 4),
        (fin2Add (fin2Add ⟨0, by decide⟩ sx) (q8Sign ⟨0, by decide⟩ bx), q8Xor ⟨0, by decide⟩ bx) = (sx, bx) := by
      decide
    exact hall x.1 x.2
  mul_one x := by
    have hall : ∀ (sx : Fin 2) (bx : Fin 4),
        (fin2Add (fin2Add sx ⟨0, by decide⟩) (q8Sign bx ⟨0, by decide⟩), q8Xor bx ⟨0, by decide⟩) = (sx, bx) := by
      decide
    exact hall x.1 x.2
  mul_left_inv x := by
    have hall : ∀ (sx : Fin 2) (bx : Fin 4),
        (fin2Add (fin2Add (fin2Add sx (q8Sign bx bx)) sx) (q8Sign bx bx), q8Xor bx bx) =
        (⟨0, by decide⟩, ⟨0, by decide⟩) := by decide
    exact hall x.1 x.2
  mul_right_inv x := by
    have hall : ∀ (sx : Fin 2) (bx : Fin 4),
        (fin2Add (fin2Add sx (fin2Add sx (q8Sign bx bx))) (q8Sign bx bx), q8Xor bx bx) =
        (⟨0, by decide⟩, ⟨0, by decide⟩) := by decide
    exact hall x.1 x.2
  toFin x := ⟨x.1.1 + 2 * x.2.1, by omega⟩
  ofFin i := (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨i.1 / 2, by omega⟩)
  toFin_ofFin i := by apply Fin.ext; dsimp only; omega
  ofFin_toFin x := by
    rcases x with ⟨sx, bx⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp only; omega)

private def q8Act (r : Fin 3) (b : Fin 4) : Fin 4 :=
  match r.1, b.1 with
  | 0, _ => b
  | 1, 0 => ⟨0, by decide⟩
  | 1, 1 => ⟨2, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, _ => ⟨1, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | _, 1 => ⟨3, by decide⟩
  | _, 2 => ⟨1, by decide⟩
  | _, _ => ⟨2, by decide⟩

private def c3Grp : FinGrp (Fin 3) 3 := cyclicGrp 3 (by decide)

private theorem q8Act_zero : ∀ b : Fin 4, q8Act ⟨0, by decide⟩ b = b := by decide

private theorem q8Act_mul : ∀ (r₁ r₂ : Fin 3) (b : Fin 4),
    q8Act (c3Grp.mul r₁ r₂) b = q8Act r₁ (q8Act r₂ b) := by decide

private theorem q8Act_xor : ∀ (r : Fin 3) (b₁ b₂ : Fin 4),
    q8Act r (q8Xor b₁ b₂) = q8Xor (q8Act r b₁) (q8Act r b₂) := by decide

private theorem q8Act_sign : ∀ (r : Fin 3) (b₁ b₂ : Fin 4),
    q8Sign (q8Act r b₁) (q8Act r b₂) = q8Sign b₁ b₂ := by decide

private def q8Aut (r : Fin 3) (q : Fin 2 × Fin 4) : Fin 2 × Fin 4 := (q.1, q8Act r q.2)

private def q8C3Mul (x y : (Fin 2 × Fin 4) × Fin 3) : (Fin 2 × Fin 4) × Fin 3 :=
  (q8Grp.mul x.1 (q8Aut x.2 y.1), c3Grp.mul x.2 y.2)

private def q8ToTuple (q : Fin 2 × Fin 4) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  match q.1.1, q.2.1 with
  | 0, 0 => (1, 0, 0, 1)
  | 0, 1 => (0, 2, 1, 0)
  | 0, 2 => (1, 1, 1, 2)
  | 0, _ => (2, 1, 1, 1)
  | _, 0 => (2, 0, 0, 2)
  | _, 1 => (0, 1, 2, 0)
  | _, 2 => (2, 2, 2, 1)
  | _, _ => (1, 2, 2, 2)

private def tPowTuple (r : Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  match r.1 with
  | 0 => (1, 0, 0, 1)
  | 1 => (1, 1, 0, 1)
  | _ => (1, 2, 0, 1)

private def q8C3ToTuple (x : (Fin 2 × Fin 4) × Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  sl23MulTuple (q8ToTuple x.1) (tPowTuple x.2)

private def allQ8C3 : List ((Fin 2 × Fin 4) × Fin 3) :=
  (List.finRange 2).flatMap fun s =>
    (List.finRange 4).flatMap fun b =>
      (List.finRange 3).map fun r => ((s, b), r)

private def tupleToQ8C3 (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : (Fin 2 × Fin 4) × Fin 3 :=
  match allQ8C3.find? (fun x => decide (q8C3ToTuple x = t)) with
  | some x => x
  | none => ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)

private theorem mem_allSL23Tuples (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) (ht : isSL23Tuple t = true) :
    t ∈ allSL23Tuples := by
  rcases t with ⟨a, b, c, d⟩
  have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
    match v, hv with
    | 0, _ => List.mem_cons_self
    | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self
    | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
    List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
      List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩

private theorem mem_allQ8C3 (x : (Fin 2 × Fin 4) × Fin 3) : x ∈ allQ8C3 := by
  rcases x with ⟨⟨s, b⟩, r⟩
  exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
    List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
      List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩⟩

private def toSL23 (x : (Fin 2 × Fin 4) × Fin 3) : SL23Elem :=
  ⟨q8C3ToTuple x, by
    have hall : allQ8C3.all (fun y => isSL23Tuple (q8C3ToTuple y)) = true := by decide
    exact List.all_eq_true.mp hall x (mem_allQ8C3 x)⟩

private def fromSL23 (g : SL23Elem) : (Fin 2 × Fin 4) × Fin 3 := tupleToQ8C3 g.1

private theorem fromSL23_toSL23 (x : (Fin 2 × Fin 4) × Fin 3) : fromSL23 (toSL23 x) = x := by
  have hall : allQ8C3.all (fun y => decide (tupleToQ8C3 (q8C3ToTuple y) = y)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x (mem_allQ8C3 x))

private theorem toSL23_fromSL23 (g : SL23Elem) : toSL23 (fromSL23 g) = g := by
  apply Subtype.ext
  have hall : allSL23Tuples.all (fun t => decide (q8C3ToTuple (tupleToQ8C3 t) = t)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall g.1 (mem_allSL23Tuples g.1 g.2))

private theorem toSL23_mul (x y : (Fin 2 × Fin 4) × Fin 3) :
    sl23Grp.mul (toSL23 x) (toSL23 y) = toSL23 (q8C3Mul x y) := by
  apply Subtype.ext
  have hall : allQ8C3.all (fun a => allQ8C3.all (fun b =>
      decide (sl23MulTuple (q8C3ToTuple a) (q8C3ToTuple b) = q8C3ToTuple (q8C3Mul a b)))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall x (mem_allQ8C3 x)
  exact of_decide_eq_true (List.all_eq_true.mp h1 y (mem_allQ8C3 y))

private theorem fromSL23_mul (g h : SL23Elem) :
    fromSL23 (sl23Grp.mul g h) = q8C3Mul (fromSL23 g) (fromSL23 h) := by
  have h1 := toSL23_mul (fromSL23 g) (fromSL23 h)
  rw [toSL23_fromSL23, toSL23_fromSL23] at h1
  rw [h1, fromSL23_toSL23]

private theorem fromSL23_one :
    fromSL23 sl23Grp.one = ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩) := by
  decide

private theorem toSL23_one :
    toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩) = sl23Grp.one := by
  apply Subtype.ext; decide

-- 6.2: Prime series HasPrimeSeries sl23Grp [2, 2, 2, 3]

private theorem isPrime_2 : IsPrimeNat 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  · omega
  · left; rfl
  · right; rfl

private theorem isPrime_3 : IsPrimeNat 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · omega
  · left; rfl
  · omega
  · right; rfl

private theorem sl23_prime_series : HasPrimeSeries sl23Grp [2, 2, 2, 3] := by
  let c1 := cyclicGrp 1 (Nat.le_refl 1)
  let c2 := cyclicGrp 2 (by decide)
  let c4 := cyclicGrp 4 (by decide)
  have h1 : HasPrimeSeriesOver c1 c2 [2] := by
    have hs := HasPrimeSeriesOver.step c1 c2 isPrime_2 [] HasPrimeSeriesOver.base
    apply hs
    refine ⟨{ toFun := fun _ => ⟨0, by decide⟩, map_one := rfl, map_mul := fun _ _ => rfl },
            { toFun := id, map_one := rfl, map_mul := fun _ _ => rfl }, ?_⟩
    refine ⟨fun a b _ => by exact Fin.ext (by omega),
            fun y => ⟨y, rfl⟩,
            fun x => ⟨fun hx => ⟨⟨0, by decide⟩, hx.symm⟩, fun ⟨_, ha⟩ => ha.symm⟩⟩
  have h2 : HasPrimeSeriesOver c1 c4 [2, 2] := by
    have hs := HasPrimeSeriesOver.step c2 c4 isPrime_2 [2] h1
    apply hs
    let ι2 : GrpHom c2 c4 :=
      { toFun := fun a => ⟨(2 * a.1) % 4, Nat.mod_lt _ (by decide)⟩
        map_one := by decide
        map_mul := by
          have hall : ∀ a b : Fin 2,
              (⟨(2 * ((a.1 + b.1) % 2)) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
              ⟨((2 * a.1) % 4 + (2 * b.1) % 4) % 4, Nat.mod_lt _ (by decide)⟩ := by decide
          exact hall }
    let π2 : GrpHom c4 c2 :=
      { toFun := fun a => ⟨a.1 % 2, Nat.mod_lt _ (by decide)⟩
        map_one := by decide
        map_mul := by
          have hall : ∀ a b : Fin 4,
              (⟨((a.1 + b.1) % 4) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
              ⟨(a.1 % 2 + b.1 % 2) % 2, Nat.mod_lt _ (by decide)⟩ := by decide
          exact hall }
    refine ⟨ι2, π2, ?_⟩
    refine ⟨fun a b hab => by
              have hval := congrArg Fin.val hab
              dsimp only [ι2] at hval
              exact Fin.ext (by omega),
            fun y => ⟨⟨y.1, by omega⟩, Fin.ext (by dsimp only [π2]; omega)⟩,
            fun x => by
              constructor
              · intro hx
                have hval := congrArg Fin.val hx
                dsimp only [π2, c2, cyclicGrp] at hval
                exact ⟨⟨x.1 / 2, by omega⟩, Fin.ext (by dsimp only [ι2]; omega)⟩
              · rintro ⟨a, ha⟩
                rw [← ha]; apply Fin.ext; dsimp only [ι2, π2, c2, cyclicGrp]; omega⟩
  have h3 : HasPrimeSeriesOver c1 q8Grp [2, 2, 2] := by
    have hs := HasPrimeSeriesOver.step c4 q8Grp isPrime_2 [2, 2] h2
    apply hs
    let ι3 : GrpHom c4 q8Grp :=
      { toFun := fun a => (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, by omega⟩)
        map_one := by decide
        map_mul := by
          have hall : ∀ a b : Fin 4,
              ((⟨((a.1 + b.1) % 4) / 2, by omega⟩ : Fin 2), (⟨((a.1 + b.1) % 4) % 2, by omega⟩ : Fin 4)) =
              q8Grp.mul (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, by omega⟩) (⟨b.1 / 2, by omega⟩, ⟨b.1 % 2, by omega⟩) := by
            decide
          exact hall }
    let π3 : GrpHom q8Grp c2 :=
      { toFun := fun q => ⟨q.2.1 / 2, by omega⟩
        map_one := by decide
        map_mul := by
          have hall : ∀ (sa sb : Fin 2) (ba bb : Fin 4),
              (⟨(q8Xor ba bb).1 / 2, by omega⟩ : Fin 2) =
              ⟨(ba.1 / 2 + bb.1 / 2) % 2, Nat.mod_lt _ (by decide)⟩ := by decide
          intro a b; exact hall a.1 b.1 a.2 b.2 }
    refine ⟨ι3, π3, ?_⟩
    refine ⟨fun a b hab => by
              have h1 := congrArg (fun p : Fin 2 × Fin 4 => p.1.1) hab
              have h2 := congrArg (fun p : Fin 2 × Fin 4 => p.2.1) hab
              dsimp only [ι3] at h1 h2
              exact Fin.ext (by omega),
            fun y => ⟨(⟨0, by decide⟩, ⟨2 * y.1, by omega⟩), Fin.ext (by dsimp only [π3]; omega)⟩,
            fun x => by
              rcases x with ⟨sx, bx⟩
              constructor
              · intro hx
                have hval := congrArg Fin.val hx
                dsimp only [π3, c2, cyclicGrp] at hval
                refine ⟨⟨2 * sx.1 + bx.1, by omega⟩, ?_⟩
                apply Prod.ext <;> (apply Fin.ext; dsimp only [ι3]; omega)
              · rintro ⟨a, ha⟩
                rw [← ha]; apply Fin.ext; dsimp only [ι3, π3, c2, cyclicGrp]; omega⟩
  have h4 : HasPrimeSeriesOver c1 sl23Grp [2, 2, 2, 3] := by
    have hs := HasPrimeSeriesOver.step q8Grp sl23Grp isPrime_3 [2, 2, 2] h3
    apply hs
    let ι4 : GrpHom q8Grp sl23Grp :=
      { toFun := fun q => toSL23 (q, ⟨0, by decide⟩)
        map_one := toSL23_one
        map_mul := fun a b => by rw [toSL23_mul]; rfl }
    let π4 : GrpHom sl23Grp c3Grp :=
      { toFun := fun g => (fromSL23 g).2
        map_one := by rw [fromSL23_one]; rfl
        map_mul := fun a b => by rw [fromSL23_mul]; rfl }
    refine ⟨ι4, π4, ?_⟩
    refine ⟨fun a b hab => by
              have h := congrArg fromSL23 hab
              rw [fromSL23_toSL23, fromSL23_toSL23] at h
              exact (Prod.mk.inj h).1,
            fun y => ⟨toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), y), by
              dsimp only [π4]; rw [fromSL23_toSL23]⟩,
            fun x => by
              constructor
              · intro hx
                refine ⟨(fromSL23 x).1, ?_⟩
                dsimp only [ι4]
                have hpair : ((fromSL23 x).1, (⟨0, by decide⟩ : Fin 3)) = fromSL23 x :=
                  Prod.ext rfl (hx.symm : (⟨0, by decide⟩ : Fin 3) = (fromSL23 x).2)
                rw [hpair, toSL23_fromSL23]
              · rintro ⟨q, hq⟩
                rw [← hq]; dsimp only [ι4, π4]; rw [fromSL23_toSL23]; rfl⟩
  exact h4

-- 6.3: No index-2 subgroup in SL(2,3)

private theorem index2_contains_sq {G : Type} {n : Nat} {grp : FinGrp G n}
    (H : Subgroup grp) (T : Transversal H 2) (g : G) :
    H.mem (grp.mul g g) := by
  have h01 : ∀ i : Fin 2, i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := fun ⟨v, hv⟩ => by
    cases v with
    | zero => left; rfl
    | succ v' =>
      right; apply Fin.ext; dsimp only; omega
  have hsame : ∀ a b : G, T.idx a = T.idx b → H.mem (grp.mul (grp.inv a) b) := by
    intro a b hab
    have hda := T.decomp a
    have hdb := T.decomp b
    rw [hda, hdb, hab, grp_inv_mul grp, grp.mul_assoc, ← grp.mul_assoc (grp.inv (T.rep (T.idx b))),
      grp.mul_left_inv, grp.one_mul]
    exact H.mul_mem _ _ (H.inv_mem _ (T.sub_mem a)) (T.sub_mem b)
  rcases h01 (T.idx grp.one) with h1 | h1 <;>
  rcases h01 (T.idx g) with hg | hg <;>
  rcases h01 (T.idx (grp.mul g g)) with hg2 | hg2
  · have := hsame grp.one (grp.mul g g) (h1.trans hg2.symm)
    rwa [grp_inv_one grp, grp.one_mul] at this
  · have := hsame grp.one g (h1.trans hg.symm)
    rw [grp_inv_one grp, grp.one_mul] at this
    exact H.mul_mem g g this this
  · have := hsame grp.one (grp.mul g g) (h1.trans hg2.symm)
    rwa [grp_inv_one grp, grp.one_mul] at this
  · have := hsame g (grp.mul g g) (hg.trans hg2.symm)
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul] at this
    exact H.mul_mem g g this this
  · have := hsame g (grp.mul g g) (hg.trans hg2.symm)
    rw [← grp.mul_assoc, grp.mul_left_inv, grp.one_mul] at this
    exact H.mul_mem g g this this
  · have := hsame grp.one (grp.mul g g) (h1.trans hg2.symm)
    rwa [grp_inv_one grp, grp.one_mul] at this
  · have := hsame grp.one g (h1.trans hg.symm)
    rw [grp_inv_one grp, grp.one_mul] at this
    exact H.mul_mem g g this this
  · have := hsame grp.one (grp.mul g g) (h1.trans hg2.symm)
    rwa [grp_inv_one grp, grp.one_mul] at this

private theorem sl23_no_index2 : ∀ H : Subgroup sl23Grp, ¬ Nonempty (Transversal H 2) := by
  intro H ⟨T⟩
  have hsq : ∀ g : SL23Elem, H.mem (sl23Grp.mul g g) := index2_contains_sq H T
  let eT := toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨1, by decide⟩)
  let eT2 := toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨2, by decide⟩)
  let eNI := toSL23 ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)
  let eI := toSL23 ((⟨0, by decide⟩, ⟨1, by decide⟩), ⟨0, by decide⟩)
  let eJ := toSL23 ((⟨0, by decide⟩, ⟨2, by decide⟩), ⟨0, by decide⟩)
  let eK := toSL23 ((⟨0, by decide⟩, ⟨3, by decide⟩), ⟨0, by decide⟩)
  have hT : H.mem eT := by
    have heq : sl23Grp.mul eT2 eT2 = eT := by apply Subtype.ext; decide
    rw [← heq]; exact hsq eT2
  have hT2 : H.mem eT2 := by
    have heq : sl23Grp.mul eT eT = eT2 := by apply Subtype.ext; decide
    rw [← heq]; exact hsq eT
  have hJ : H.mem eJ := by
    let g1 := toSL23 ((⟨0, by decide⟩, ⟨1, by decide⟩), ⟨2, by decide⟩)
    have h1 := hsq g1
    have h2 := H.mul_mem _ _ h1 hT2
    have h3 := H.mul_mem _ _ h2 (hsq eI)
    have heq : sl23Grp.mul (sl23Grp.mul (sl23Grp.mul g1 g1) eT2) (sl23Grp.mul eI eI) = eJ := by
      apply Subtype.ext; decide
    rwa [heq] at h3
  have hK : H.mem eK := by
    let g2 := toSL23 ((⟨0, by decide⟩, ⟨2, by decide⟩), ⟨2, by decide⟩)
    have h1 := hsq g2
    have h2 := H.mul_mem _ _ h1 hT2
    have h3 := H.mul_mem _ _ h2 (hsq eI)
    have heq : sl23Grp.mul (sl23Grp.mul (sl23Grp.mul g2 g2) eT2) (sl23Grp.mul eI eI) = eK := by
      apply Subtype.ext; decide
    rwa [heq] at h3
  have hI : H.mem eI := by
    have heq : sl23Grp.mul eJ eK = eI := by apply Subtype.ext; decide
    rw [← heq]; exact H.mul_mem _ _ hJ hK
  have hNI : H.mem eNI := by
    have heq : sl23Grp.mul eI eI = eNI := by apply Subtype.ext; decide
    rw [← heq]; exact hsq eI
  have hall : ∀ g : SL23Elem, H.mem g := by
    intro g
    rw [← toSL23_fromSL23 g]
    rcases fromSL23 g with ⟨⟨⟨sv, hsv⟩, ⟨bv, hbv⟩⟩, ⟨rv, hrv⟩⟩
    have hq : H.mem (toSL23 ((⟨sv, hsv⟩, ⟨bv, hbv⟩), ⟨0, by decide⟩)) := by
      match sv, hsv, bv, hbv with
      | 0, _, 0, _ => rw [toSL23_one]; exact H.one_mem
      | 0, _, 1, _ => exact hI
      | 0, _, 2, _ => exact hJ
      | 0, _, 3, _ => exact hK
      | 1, _, 0, _ => exact hNI
      | 1, _, 1, _ =>
        have heq : sl23Grp.mul eNI eI = toSL23 ((⟨1, by decide⟩, ⟨1, by decide⟩), ⟨0, by decide⟩) := by
          apply Subtype.ext; decide
        rw [← heq]; exact H.mul_mem _ _ hNI hI
      | 1, _, 2, _ =>
        have heq : sl23Grp.mul eNI eJ = toSL23 ((⟨1, by decide⟩, ⟨2, by decide⟩), ⟨0, by decide⟩) := by
          apply Subtype.ext; decide
        rw [← heq]; exact H.mul_mem _ _ hNI hJ
      | 1, _, 3, _ =>
        have heq : sl23Grp.mul eNI eK = toSL23 ((⟨1, by decide⟩, ⟨3, by decide⟩), ⟨0, by decide⟩) := by
          apply Subtype.ext; decide
        rw [← heq]; exact H.mul_mem _ _ hNI hK
    have hr : H.mem (toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨rv, hrv⟩)) := by
      match rv, hrv with
      | 0, _ => rw [toSL23_one]; exact H.one_mem
      | 1, _ => exact hT
      | 2, _ => exact hT2
    have hmul := H.mul_mem _ _ hq hr
    rw [toSL23_mul] at hmul
    have hsimp : ∀ (s : Fin 2) (b : Fin 4) (r : Fin 3),
        q8C3Mul ((s, b), ⟨0, by decide⟩) ((⟨0, by decide⟩, ⟨0, by decide⟩), r) = ((s, b), r) := by
      decide
    rwa [hsimp] at hmul
  have h01 : H.mem (sl23Grp.mul (sl23Grp.inv (T.rep ⟨0, by decide⟩)) (T.rep ⟨1, by decide⟩)) :=
    H.mul_mem _ _ (H.inv_mem _ (hall _)) (hall _)
  have hu0 := (T.unique ⟨0, by decide⟩ (sl23Grp.mul (sl23Grp.inv (T.rep ⟨0, by decide⟩)) (T.rep ⟨1, by decide⟩)) h01).1
  rw [← sl23Grp.mul_assoc, sl23Grp.mul_right_inv, sl23Grp.one_mul] at hu0
  have hu1 := (T.unique ⟨1, by decide⟩ sl23Grp.one H.one_mem).1
  rw [sl23Grp.mul_one] at hu1
  have hcontra : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hu0.symm.trans hu1
  exact absurd hcontra (by decide)

-- 6.4: Explicit 2-dimensional irreducible representation of SL(2,3) over any alg-closed char-0 field K

private def matScale {K : Type} [Field K] {d : Nat} (c : K) (A : Mat K d) : Mat K d :=
  fun r j => c * A r j

private theorem finSum_two {K : Type} [Field K] (f : Fin 2 → K) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have hr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  dsimp only [finSum]
  rw [hr]
  simp only [List.foldl, zero_add]

private def mat2 {K : Type} (a b c d : K) : Mat K 2 := fun r c' =>
  match r.1, c'.1 with
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | _, _ => d

private theorem exists_sqrt_neg_one {K : Type} [Field K] (hK : IsAlgClosedChar0 K) :
    ∃ i : K, i * i = -(1 : K) := by
  let A : Mat K 2 := mat2 0 (-1) 1 0
  rcases hK.has_eigenvalue (by decide : 0 < 2) A with ⟨lam, v, hv, heig⟩
  have h0 : matVec A v ⟨0, by decide⟩ = lam * v ⟨0, by decide⟩ := congrFun heig ⟨0, by decide⟩
  have h1 : matVec A v ⟨1, by decide⟩ = lam * v ⟨1, by decide⟩ := congrFun heig ⟨1, by decide⟩
  have hm0 : matVec A v ⟨0, by decide⟩ = -(v ⟨1, by decide⟩) := by
    dsimp only [matVec]; rw [finSum_two]; simp [A, mat2]
  have hm1 : matVec A v ⟨1, by decide⟩ = v ⟨0, by decide⟩ := by
    dsimp only [matVec]; rw [finSum_two]; simp [A, mat2]
  rw [hm0] at h0; rw [hm1] at h1
  have hv0 : v ⟨0, by decide⟩ ≠ 0 := by
    intro hz
    have hz1 : v ⟨1, by decide⟩ = 0 := by
      rw [hz, mul_zero] at h0
      exact neg_eq_zero.mp h0
    apply hv; funext ⟨j, hj⟩; match j, hj with
    | 0, _ => exact hz
    | 1, _ => exact hz1
  have hsq : lam * lam * v ⟨0, by decide⟩ = -(1 : K) * v ⟨0, by decide⟩ := by
    calc lam * lam * v ⟨0, by decide⟩ = lam * (lam * v ⟨0, by decide⟩) := by rw [mul_assoc]
      _ = lam * (-(v ⟨1, by decide⟩)) := by rw [h0]
      _ = -(lam * v ⟨1, by decide⟩) := by rw [mul_neg]
      _ = -(v ⟨0, by decide⟩) := by rw [h1]
      _ = -(1 : K) * v ⟨0, by decide⟩ := by rw [neg_mul, one_mul]
  exact ⟨lam, mul_right_cancel₀ hv0 hsq⟩

private theorem mat2_mul {K : Type} [Field K] (a b c d e f g h : K) :
    matMul (mat2 a b c d) (mat2 e f g h) =
    mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  funext ⟨r, hr⟩ ⟨c', hc'⟩
  match r, hr, c', hc' with
  | 0, _, 0, _ => dsimp only [matMul]; rw [finSum_two]; rfl
  | 0, _, 1, _ => dsimp only [matMul]; rw [finSum_two]; rfl
  | 1, _, 0, _ => dsimp only [matMul]; rw [finSum_two]; rfl
  | 1, _, 1, _ => dsimp only [matMul]; rw [finSum_two]; rfl

private theorem mat2_ext {K : Type} {a b c d e f g h : K}
    (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    mat2 a b c d = mat2 e f g h := by
  rw [h1, h2, h3, h4]

private def q8BasisMat {K : Type} [Field K] (i : K) (b : Fin 4) : Mat K 2 :=
  match b.1 with
  | 0 => mat2 1 0 0 1
  | 1 => mat2 i 0 0 (-i)
  | 2 => mat2 0 1 (-1) 0
  | _ => mat2 0 i i 0

private def q8Mat {K : Type} [Field K] (i : K) (q : Fin 2 × Fin 4) : Mat K 2 :=
  if q.1.1 = 0 then q8BasisMat i q.2 else matScale (-1) (q8BasisMat i q.2)

private def tMat {K : Type} [Field K] (i : K) : Mat K 2 :=
  let h2 := ((2 : K))⁻¹
  mat2 (h2 * (-1 - i)) (h2 * (-1 - i)) (h2 * (1 - i)) (h2 * (-1 + i))

private def tMat2 {K : Type} [Field K] (i : K) : Mat K 2 :=
  let h2 := ((2 : K))⁻¹
  mat2 (h2 * (-1 + i)) (h2 * (1 + i)) (h2 * (-1 + i)) (h2 * (-1 - i))

private def tPowMat {K : Type} [Field K] (i : K) (r : Fin 3) : Mat K 2 :=
  match r.1 with
  | 0 => mat2 1 0 0 1
  | 1 => tMat i
  | _ => tMat2 i

private theorem two_ne_zero_of_char0 {K : Type} [Field K] (hK : IsAlgClosedChar0 K) :
    (2 : K) ≠ 0 := by
  have h := hK.char_zero 2 (by decide)
  simpa using h

private theorem matScale_neg_one_mat2 {K : Type} [Field K] (a b c d : K) :
    matScale (-1 : K) (mat2 a b c d) = mat2 (-a) (-b) (-c) (-d) := by
  funext ⟨r, hr⟩ ⟨c', hc'⟩
  match r, hr, c', hc' with
  | 0, _, 0, _ => simp [matScale, mat2]
  | 0, _, 1, _ => simp [matScale, mat2]
  | 1, _, 0, _ => simp [matScale, mat2]
  | 1, _, 1, _ => simp [matScale, mat2]

private theorem q8BasisMat_mul {K : Type} [Field K] {i : K} (hi : i * i = -1) (b₁ b₂ : Fin 4) :
    matMul (q8BasisMat i b₁) (q8BasisMat i b₂) = q8Mat i (q8Sign b₁ b₂, q8Xor b₁ b₂) := by
  rcases b₁ with ⟨v₁, hv₁⟩; rcases b₂ with ⟨v₂, hv₂⟩
  match v₁, hv₁, v₂, hv₂ with
  | 0, _, 0, _ => change matMul (mat2 1 0 0 1) (mat2 1 0 0 1) = mat2 1 0 0 1; rw [mat2_mul]; apply mat2_ext <;> simp
  | 0, _, 1, _ => change matMul (mat2 1 0 0 1) (mat2 i 0 0 (-i)) = mat2 i 0 0 (-i); rw [mat2_mul]; apply mat2_ext <;> simp
  | 0, _, 2, _ => change matMul (mat2 1 0 0 1) (mat2 0 1 (-1) 0) = mat2 0 1 (-1) 0; rw [mat2_mul]; apply mat2_ext <;> simp
  | 0, _, 3, _ => change matMul (mat2 1 0 0 1) (mat2 0 i i 0) = mat2 0 i i 0; rw [mat2_mul]; apply mat2_ext <;> simp
  | 1, _, 0, _ => change matMul (mat2 i 0 0 (-i)) (mat2 1 0 0 1) = mat2 i 0 0 (-i); rw [mat2_mul]; apply mat2_ext <;> simp
  | 1, _, 1, _ => change matMul (mat2 i 0 0 (-i)) (mat2 i 0 0 (-i)) = matScale (-1) (mat2 1 0 0 1); rw [mat2_mul, matScale_neg_one_mat2]; apply mat2_ext <;> simp [hi]
  | 1, _, 2, _ => change matMul (mat2 i 0 0 (-i)) (mat2 0 1 (-1) 0) = mat2 0 i i 0; rw [mat2_mul]; apply mat2_ext <;> simp
  | 1, _, 3, _ => change matMul (mat2 i 0 0 (-i)) (mat2 0 i i 0) = matScale (-1) (mat2 0 1 (-1) 0); rw [mat2_mul, matScale_neg_one_mat2]; apply mat2_ext <;> simp [hi]
  | 2, _, 0, _ => change matMul (mat2 0 1 (-1) 0) (mat2 1 0 0 1) = mat2 0 1 (-1) 0; rw [mat2_mul]; apply mat2_ext <;> simp
  | 2, _, 1, _ => change matMul (mat2 0 1 (-1) 0) (mat2 i 0 0 (-i)) = matScale (-1) (mat2 0 i i 0); rw [mat2_mul, matScale_neg_one_mat2]; apply mat2_ext <;> simp
  | 2, _, 2, _ => change matMul (mat2 0 1 (-1) 0) (mat2 0 1 (-1) 0) = matScale (-1) (mat2 1 0 0 1); rw [mat2_mul, matScale_neg_one_mat2]; apply mat2_ext <;> simp
  | 2, _, 3, _ => change matMul (mat2 0 1 (-1) 0) (mat2 0 i i 0) = mat2 i 0 0 (-i); rw [mat2_mul]; apply mat2_ext <;> simp
  | 3, _, 0, _ => change matMul (mat2 0 i i 0) (mat2 1 0 0 1) = mat2 0 i i 0; rw [mat2_mul]; apply mat2_ext <;> simp
  | 3, _, 1, _ => change matMul (mat2 0 i i 0) (mat2 i 0 0 (-i)) = mat2 0 1 (-1) 0; rw [mat2_mul]; apply mat2_ext <;> simp [hi]
  | 3, _, 2, _ => change matMul (mat2 0 i i 0) (mat2 0 1 (-1) 0) = matScale (-1) (mat2 i 0 0 (-i)); rw [mat2_mul, matScale_neg_one_mat2]; apply mat2_ext <;> simp
  | 3, _, 3, _ => change matMul (mat2 0 i i 0) (mat2 0 i i 0) = matScale (-1) (mat2 1 0 0 1); rw [mat2_mul, matScale_neg_one_mat2]; apply mat2_ext <;> simp [hi]

private theorem matMul_scale_left {K : Type} [Field K] (c : K) (A B : Mat K 2) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext r j
  dsimp only [matMul, matScale]
  rw [finSum_two, finSum_two, mul_add, mul_assoc, mul_assoc]

private theorem matMul_scale_right {K : Type} [Field K] (c : K) (A B : Mat K 2) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext r j
  dsimp only [matMul, matScale]
  rw [finSum_two, finSum_two, mul_add, mul_left_comm c (A r ⟨0, by decide⟩), mul_left_comm c (A r ⟨1, by decide⟩)]

private theorem matScale_comp {K : Type} [Field K] {d : Nat} (a b : K) (A : Mat K d) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext r j; dsimp only [matScale]; rw [mul_assoc]

private theorem matScale_one {K : Type} [Field K] {d : Nat} (A : Mat K d) :
    matScale (1 : K) A = A := by
  funext r j; dsimp only [matScale]; rw [one_mul]

private theorem q8Mat_mul {K : Type} [Field K] {i : K} (hi : i * i = -1) (q₁ q₂ : Fin 2 × Fin 4) :
    matMul (q8Mat i q₁) (q8Mat i q₂) = q8Mat i (q8Grp.mul q₁ q₂) := by
  rcases q₁ with ⟨⟨s₁, hs₁⟩, b₁⟩; rcases q₂ with ⟨⟨s₂, hs₂⟩, b₂⟩
  have hbase := q8BasisMat_mul hi b₁ b₂
  dsimp only [q8Mat, q8Grp] at hbase ⊢
  match s₁, hs₁, s₂, hs₂ with
  | 0, _, 0, _ =>
    simp only [↓reduceIte]
    rw [hbase]
    have h0 : fin2Add (fin2Add ⟨0, by decide⟩ ⟨0, by decide⟩) (q8Sign b₁ b₂) = q8Sign b₁ b₂ := by
      rw [fin2Add_zero, zero_fin2Add]
    rw [h0]
  | 0, _, 1, _ =>
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rw [matMul_scale_right, hbase]
    cases hs : (q8Sign b₁ b₂).1 with
    | zero =>
      have h0 : q8Sign b₁ b₂ = ⟨0, by decide⟩ := Fin.ext hs
      simp [h0, fin2Add]
    | succ k =>
      have hlt := (q8Sign b₁ b₂).2
      rw [hs] at hlt
      have hk0 : k = 0 := by omega
      have h1 : q8Sign b₁ b₂ = ⟨1, by decide⟩ := Fin.ext (by rw [hs, hk0])
      simp [h1, fin2Add, matScale_comp, matScale_one]
  | 1, _, 0, _ =>
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rw [matMul_scale_left, hbase]
    cases hs : (q8Sign b₁ b₂).1 with
    | zero =>
      have h0 : q8Sign b₁ b₂ = ⟨0, by decide⟩ := Fin.ext hs
      simp [h0, fin2Add]
    | succ k =>
      have hlt := (q8Sign b₁ b₂).2
      rw [hs] at hlt
      have hk0 : k = 0 := by omega
      have h1 : q8Sign b₁ b₂ = ⟨1, by decide⟩ := Fin.ext (by rw [hs, hk0])
      simp [h1, fin2Add, matScale_comp, matScale_one]
  | 1, _, 1, _ =>
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [matMul_scale_left, matMul_scale_right, matScale_comp]
    have hneg : (-1 : K) * (-1 : K) = 1 := by simp
    rw [hneg, matScale_one, hbase]
    have h0 : fin2Add (fin2Add ⟨1, by decide⟩ ⟨1, by decide⟩) (q8Sign b₁ b₂) = q8Sign b₁ b₂ := by
      rw [fin2Add_self, zero_fin2Add]
    rw [h0]

private theorem quarter_mul {K : Type} [Field K] (a b : K) :
    (((2 : K))⁻¹ * a) * (((2 : K))⁻¹ * b) = ((2 : K))⁻¹ * ((2 : K))⁻¹ * (a * b) := by
  rw [mul_mul_mul_comm]

private theorem tMat_mul_tMat {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0) :
    matMul (tMat i) (tMat i) = tMat2 i := by
  dsimp only [tMat, tMat2]
  rw [mat2_mul]
  have h11 : (-1 - i) * (-1 - i) + (-1 - i) * (1 - i) = (2 : K) * (-1 + i) := by
    rw [← mul_add]
    have hsum : (-1 - i) + (1 - i) = -(2 : K) * i := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm, neg_add_cancel, zero_add,
        ← neg_add, ← two_mul, neg_mul]
    rw [hsum, sub_mul, neg_mul, one_mul, neg_mul, neg_neg, mul_neg, sub_neg_eq_add,
      mul_comm i ((2 : K) * i), mul_assoc, hi, mul_neg, mul_one, mul_add, mul_neg, mul_one, add_comm]
  have h12 : (-1 - i) * (-1 - i) + (-1 - i) * (-1 + i) = (2 : K) * (1 + i) := by
    rw [← mul_add]
    have hsum : (-1 - i) + (-1 + i) = -(2 : K) := by
      rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero, ← neg_add, one_add_one_eq_two]
    rw [hsum, sub_mul, neg_mul, one_mul, mul_neg, neg_neg, sub_neg_eq_add, mul_add, mul_one, mul_comm i 2]
  have h21 : (1 - i) * (-1 - i) + (-1 + i) * (1 - i) = (2 : K) * (-1 + i) := by
    rw [mul_comm (-1 + i) (1 - i), ← mul_add]
    have hsum : (-1 - i) + (-1 + i) = -(2 : K) := by
      rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero, ← neg_add, one_add_one_eq_two]
    rw [hsum, sub_mul, one_mul, mul_neg, sub_neg_eq_add, mul_add, mul_neg, mul_one, mul_comm i 2]
  have h22 : (1 - i) * (-1 - i) + (-1 + i) * (-1 + i) = (2 : K) * (-1 - i) := by
    have hprod1 : (1 - i) * (-1 - i) = -(2 : K) := by
      rw [sub_mul, one_mul, mul_sub, mul_neg, mul_one, hi, sub_neg_eq_add]
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_assoc, ← add_assoc (-i),
        neg_add_cancel, zero_add, ← neg_add, one_add_one_eq_two]
    have hprod2 : (-1 + i) * (-1 + i) = -(2 : K) * i := by
      rw [add_mul, mul_add, mul_add, neg_mul, one_mul, mul_neg, mul_one, neg_neg, hi,
        neg_mul, one_mul, add_comm 1 (-i), add_assoc (-i) 1, add_comm 1 (-i + -1),
        add_assoc (-i) (-1) 1, neg_add_cancel, add_zero, ← neg_add, ← two_mul, neg_mul]
    rw [hprod1, hprod2, mul_sub, mul_neg, mul_one, sub_eq_add_neg, neg_mul]
  have hsimp : ∀ x y z : K, x + y = (2 : K) * z →
      ((2 : K))⁻¹ * ((2 : K))⁻¹ * x + ((2 : K))⁻¹ * ((2 : K))⁻¹ * y = ((2 : K))⁻¹ * z := by
    intro x y z hxyz
    rw [← mul_add, hxyz, mul_assoc, ← mul_assoc ((2 : K))⁻¹ (2 : K), inv_mul_cancel₀ h2, one_mul]
  apply mat2_ext
  · rw [quarter_mul, quarter_mul]; exact hsimp _ _ _ h11
  · rw [quarter_mul, quarter_mul]; exact hsimp _ _ _ h12
  · rw [quarter_mul, quarter_mul]; exact hsimp _ _ _ h21
  · rw [quarter_mul, quarter_mul]; exact hsimp _ _ _ h22

private theorem tMat_mul_tMat2 {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0) :
    matMul (tMat i) (tMat2 i) = mat2 1 0 0 1 := by
  dsimp only [tMat, tMat2]
  rw [mat2_mul]
  have h11 : (-1 - i) * (-1 + i) + (-1 - i) * (-1 + i) = (2 : K) * (2 : K) := by
    have hp : (-1 - i) * (-1 + i) = 2 := by
      rw [sub_mul, neg_mul, one_mul, mul_add, mul_neg, mul_one, hi,
        sub_eq_add_neg, neg_add, neg_neg, neg_add, neg_neg,
        add_assoc 1 (-i), ← add_assoc (-i) i, neg_add_cancel, zero_add, neg_neg, one_add_one_eq_two]
    rw [hp, ← two_mul]
  have h12 : (-1 - i) * (1 + i) + (-1 - i) * (-1 - i) = 0 := by
    rw [← mul_add]
    have : (1 + i) + (-1 - i) = 0 := by
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_neg_cancel, add_zero]
    rw [this, mul_zero]
  have h21 : (1 - i) * (-1 + i) + (-1 + i) * (-1 + i) = 0 := by
    rw [← add_mul]
    have : (1 - i) + (-1 + i) = 0 := by
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, neg_add_cancel, add_zero]
    rw [this, zero_mul]
  have h22 : (1 - i) * (1 + i) + (-1 + i) * (-1 - i) = (2 : K) * (2 : K) := by
    have hp1 : (1 - i) * (1 + i) = 2 := by
      rw [sub_mul, one_mul, mul_add, mul_one, hi, sub_eq_add_neg, neg_add, neg_neg,
        add_assoc 1 i, ← add_assoc i (-i), add_neg_cancel, zero_add, one_add_one_eq_two]
    have hp2 : (-1 + i) * (-1 - i) = 2 := by
      rw [mul_comm (-1 + i) (-1 - i)]
      rw [sub_mul, neg_mul, one_mul, mul_add, mul_neg, mul_one, hi,
        sub_eq_add_neg, neg_add, neg_neg, neg_add, neg_neg,
        add_assoc 1 (-i), ← add_assoc (-i) i, neg_add_cancel, zero_add, neg_neg, one_add_one_eq_two]
    rw [hp1, hp2, ← two_mul]
  have h4 : ∀ x y : K, x + y = (2 : K) * (2 : K) →
      ((2 : K))⁻¹ * ((2 : K))⁻¹ * x + ((2 : K))⁻¹ * ((2 : K))⁻¹ * y = 1 := by
    intro x y hxy
    rw [← mul_add, hxy, mul_assoc, ← mul_assoc ((2 : K))⁻¹ (2 : K), inv_mul_cancel₀ h2,
      one_mul, inv_mul_cancel₀ h2]
  have h0 : ∀ x y : K, x + y = 0 →
      ((2 : K))⁻¹ * ((2 : K))⁻¹ * x + ((2 : K))⁻¹ * ((2 : K))⁻¹ * y = 0 := by
    intro x y hxy
    rw [← mul_add, hxy, mul_zero]
  apply mat2_ext
  · rw [quarter_mul]; exact h4 _ _ h11
  · rw [quarter_mul, quarter_mul]; exact h0 _ _ h12
  · rw [quarter_mul, quarter_mul]; exact h0 _ _ h21
  · rw [quarter_mul, quarter_mul]; exact h4 _ _ h22

private theorem tMat2_mul_tMat {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0) :
    matMul (tMat2 i) (tMat i) = mat2 1 0 0 1 := by
  rw [← tMat_mul_tMat hi h2, matMul_assoc, tMat_mul_tMat hi h2, tMat_mul_tMat2 hi h2]

private theorem mat2_one_mul {K : Type} [Field K] (A : Mat K 2) :
    matMul (mat2 1 0 0 1) A = A := by
  funext ⟨r, hr⟩ ⟨c, hc⟩
  match r, hr, c, hc with
  | 0, _, 0, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]
  | 0, _, 1, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]
  | 1, _, 0, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]
  | 1, _, 1, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]

private theorem mat2_mul_one {K : Type} [Field K] (A : Mat K 2) :
    matMul A (mat2 1 0 0 1) = A := by
  funext ⟨r, hr⟩ ⟨c, hc⟩
  match r, hr, c, hc with
  | 0, _, 0, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]
  | 0, _, 1, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]
  | 1, _, 0, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]
  | 1, _, 1, _ => dsimp only [matMul]; rw [finSum_two]; simp [mat2]

private theorem tMat2_mul_tMat2 {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0) :
    matMul (tMat2 i) (tMat2 i) = tMat i := by
  rw [← tMat_mul_tMat hi h2, matMul_assoc, tMat_mul_tMat hi h2, tMat_mul_tMat2 hi h2]
  exact mat2_mul_one (tMat i)

private theorem tPowMat_mul {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (r₁ r₂ : Fin 3) :
    matMul (tPowMat i r₁) (tPowMat i r₂) = tPowMat i (c3Grp.mul r₁ r₂) := by
  rcases r₁ with ⟨v₁, hv₁⟩; rcases r₂ with ⟨v₂, hv₂⟩
  match v₁, hv₁, v₂, hv₂ with
  | 0, _, 0, _ => exact mat2_one_mul _
  | 0, _, 1, _ => exact mat2_one_mul _
  | 0, _, 2, _ => exact mat2_one_mul _
  | 1, _, 0, _ => exact mat2_mul_one _
  | 1, _, 1, _ => exact tMat_mul_tMat hi h2
  | 1, _, 2, _ =>
    have hc : c3Grp.mul ⟨1, by decide⟩ ⟨2, by decide⟩ = ⟨0, by decide⟩ := by decide
    rw [hc]; exact tMat_mul_tMat2 hi h2
  | 2, _, 0, _ => exact mat2_mul_one _
  | 2, _, 1, _ =>
    have hc : c3Grp.mul ⟨2, by decide⟩ ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
    rw [hc]; exact tMat2_mul_tMat hi h2
  | 2, _, 2, _ =>
    have hc : c3Grp.mul ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨1, by decide⟩ := by decide
    rw [hc]; exact tMat2_mul_tMat2 hi h2

private theorem tMat_conj_basis {K : Type} [Field K] {i : K} (hi : i * i = -1)
    (b : Fin 4) :
    matMul (tMat i) (q8BasisMat i b) = matMul (q8BasisMat i (q8Act ⟨1, by decide⟩ b)) (tMat i) := by
  have he1 : (-1 - i) * i = 1 - i := by
    rw [sub_mul, neg_mul, one_mul, hi, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  have he2 : (-1 - i) * (-i) = -1 + i := by
    rw [mul_neg, he1, neg_sub, sub_eq_add_neg, add_comm]
  have he3 : (1 - i) * i = 1 + i := by
    rw [sub_mul, one_mul, hi, sub_neg_eq_add, add_comm]
  have he4 : (-1 + i) * (-i) = 1 + i := by
    rw [mul_neg, add_mul, neg_mul, one_mul, hi, neg_add, neg_neg, neg_neg, add_comm]
  have he5 : (-1 + i) * i = -1 - i := by
    rw [add_mul, neg_mul, one_mul, hi, add_comm, sub_eq_add_neg]
  have he6 : -(-1 - i) = 1 + i := by
    rw [neg_sub, sub_neg_eq_add, add_comm]
  have he7 : -(1 - i) = -1 + i := by
    rw [neg_sub, sub_eq_add_neg, add_comm]
  have he8 : -(-1 + i) = 1 - i := by
    rw [neg_add, neg_neg, sub_eq_add_neg]
  rcases b with ⟨v, hv⟩
  match v, hv with
  | 0, _ =>
    change matMul (tMat i) (mat2 1 0 0 1) = matMul (mat2 1 0 0 1) (tMat i)
    rw [mat2_mul_one, mat2_one_mul]
  | 1, _ =>
    change matMul (tMat i) (mat2 i 0 0 (-i)) = matMul (mat2 0 1 (-1) 0) (tMat i)
    dsimp only [tMat]
    rw [mat2_mul, mat2_mul]
    apply mat2_ext
    · rw [mul_zero, add_zero, zero_mul, zero_add, one_mul, mul_assoc, he1]
    · rw [mul_zero, zero_add, zero_mul, zero_add, one_mul, mul_assoc, he2]
    · rw [mul_zero, add_zero, zero_mul, add_zero, neg_mul, one_mul, mul_assoc, he3, ← mul_neg, he6]
    · rw [mul_zero, zero_add, zero_mul, add_zero, neg_mul, one_mul, mul_assoc, he4, ← mul_neg, he6]
  | 2, _ =>
    change matMul (tMat i) (mat2 0 1 (-1) 0) = matMul (mat2 0 i i 0) (tMat i)
    dsimp only [tMat]
    rw [mat2_mul, mat2_mul]
    apply mat2_ext
    · rw [mul_zero, zero_add, zero_mul, zero_add, mul_neg, mul_one, mul_comm i, mul_assoc, he3, ← mul_neg, he6]
    · rw [mul_zero, add_zero, zero_mul, zero_add, mul_one, mul_comm i, mul_assoc, he5]
    · rw [mul_zero, zero_add, zero_mul, add_zero, mul_neg, mul_one, mul_comm i, mul_assoc, he1, ← mul_neg, he8]
    · rw [mul_zero, add_zero, zero_mul, add_zero, mul_one, mul_comm i, mul_assoc, he1]
  | 3, _ =>
    change matMul (tMat i) (mat2 0 i i 0) = matMul (mat2 i 0 0 (-i)) (tMat i)
    dsimp only [tMat]
    rw [mat2_mul, mat2_mul]
    apply mat2_ext
    · rw [mul_zero, zero_add, zero_mul, add_zero, mul_comm i]
    · rw [mul_zero, add_zero, zero_mul, add_zero, mul_comm i]
    · rw [mul_zero, zero_add, zero_mul, zero_add, mul_assoc, he5, mul_comm (-i), mul_assoc, mul_neg, he3, ← he6, neg_neg]
    · rw [mul_zero, add_zero, zero_mul, zero_add, mul_assoc, he3, mul_comm (-i), mul_assoc, he4]

private theorem tPowMat_conj_q8 {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (r : Fin 3) (q : Fin 2 × Fin 4) :
    matMul (tPowMat i r) (q8Mat i q) = matMul (q8Mat i (q8Aut r q)) (tPowMat i r) := by
  have hstep : ∀ q : Fin 2 × Fin 4,
      matMul (tMat i) (q8Mat i q) = matMul (q8Mat i (q8Aut ⟨1, by decide⟩ q)) (tMat i) := by
    rintro ⟨⟨s, hs⟩, b⟩
    dsimp only [q8Mat, q8Aut]
    match s, hs with
    | 0, _ => exact tMat_conj_basis hi b
    | 1, _ =>
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [matMul_scale_right, matMul_scale_left, tMat_conj_basis hi b]
  rcases r with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ =>
    change matMul (mat2 1 0 0 1) (q8Mat i q) = matMul (q8Mat i (q8Aut ⟨0, by decide⟩ q)) (mat2 1 0 0 1)
    dsimp only [q8Aut]; rw [q8Act_zero, mat2_one_mul, mat2_mul_one]
  | 1, _ => exact hstep q
  | 2, _ =>
    change matMul (tMat2 i) (q8Mat i q) = matMul (q8Mat i (q8Aut ⟨2, by decide⟩ q)) (tMat2 i)
    rw [← tMat_mul_tMat hi h2, matMul_assoc, hstep q, ← matMul_assoc, hstep (q8Aut ⟨1, by decide⟩ q),
      matMul_assoc]
    congr 1; congr 1
    rcases q with ⟨s, b⟩
    dsimp only [q8Aut]
    have h := q8Act_mul ⟨1, by decide⟩ ⟨1, by decide⟩ b
    exact Prod.ext rfl h.symm

private def sl23Rep2 {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0) :
    MatRep K sl23Grp 2 where
  mat g := matMul (q8Mat i (fromSL23 g).1) (tPowMat i (fromSL23 g).2)
  map_one := by
    rw [fromSL23_one]
    change matMul (mat2 1 0 0 1) (mat2 1 0 0 1) = matId 2
    rw [mat2_mul]
    funext ⟨r, hr⟩ ⟨c, hc⟩
    match r, hr, c, hc with
    | 0, _, 0, _ => simp [mat2, matId]
    | 0, _, 1, _ => simp [mat2, matId]
    | 1, _, 0, _ => simp [mat2, matId]
    | 1, _, 1, _ => simp [mat2, matId]
  map_mul g h := by
    rw [fromSL23_mul]
    dsimp only [q8C3Mul]
    rw [← q8Mat_mul hi, ← tPowMat_mul hi h2, matMul_assoc, ← matMul_assoc (q8Mat i (q8Aut _ _)),
      ← tPowMat_conj_q8 hi h2, matMul_assoc, matMul_assoc]

private theorem sl23Rep2_irred {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0) :
    IsIrred (sl23Rep2 hi h2) := by
  refine ⟨by decide, fun W hW => ?_⟩
  by_cases hne : ∃ v : Vec K 2, W.mem v ∧ v ≠ vecZero
  · right
    rcases hne with ⟨v, hvW, hv0⟩
    have h2i_ne : (2 : K) * i ≠ 0 := by
      intro h; rcases mul_eq_zero.mp h with h2z | hiz
      · exact h2 h2z
      · rw [hiz, zero_mul] at hi; exact (zero_ne_one : (0 : K) ≠ 1) (neg_eq_zero.mp hi.symm).symm
    let eI := toSL23 ((⟨0, by decide⟩, ⟨1, by decide⟩), ⟨0, by decide⟩)
    let eJ := toSL23 ((⟨0, by decide⟩, ⟨2, by decide⟩), ⟨0, by decide⟩)
    have hmatI : (sl23Rep2 hi h2).mat eI = mat2 i 0 0 (-i) := by
      dsimp only [sl23Rep2, eI]; rw [fromSL23_toSL23]
      change matMul (mat2 i 0 0 (-i)) (mat2 1 0 0 1) = mat2 i 0 0 (-i)
      rw [mat2_mul_one]
    have hmatJ : (sl23Rep2 hi h2).mat eJ = mat2 0 1 (-1) 0 := by
      dsimp only [sl23Rep2, eJ]; rw [fromSL23_toSL23]
      change matMul (mat2 0 1 (-1) 0) (mat2 1 0 0 1) = mat2 0 1 (-1) 0
      rw [mat2_mul_one]
    have hIv : W.mem (matVec (mat2 i 0 0 (-i)) v) := by
      rw [← hmatI]; exact hW eI v hvW
    have hsum : matVec (mat2 i 0 0 (-i)) v = fun j => if j.1 = 0 then i * v ⟨0, by decide⟩ else (-i) * v ⟨1, by decide⟩ := by
      funext ⟨j, hj⟩; match j, hj with
      | 0, _ => dsimp only [matVec]; rw [finSum_two]; simp [mat2]
      | 1, _ => dsimp only [matVec]; rw [finSum_two]; simp [mat2]
    have hv_e0 : W.mem (vecScale (v ⟨0, by decide⟩) (stdBasis (K := K) (d := 2) ⟨0, by decide⟩)) := by
      have hcomb := W.add_mem _ _ hIv (W.smul_mem i _ hvW)
      have hscaled := W.smul_mem ((2 : K) * i)⁻¹ _ hcomb
      have heq : vecScale ((2 : K) * i)⁻¹ (vecAdd (matVec (mat2 i 0 0 (-i)) v) (vecScale i v)) =
          vecScale (v ⟨0, by decide⟩) (stdBasis (K := K) (d := 2) ⟨0, by decide⟩) := by
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ =>
          dsimp only [vecScale, vecAdd, stdBasis]
          rw [hsum]; simp only [ite_true]
          rw [← add_mul, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2i_ne, one_mul, mul_one]
        | 1, _ =>
          dsimp only [vecScale, vecAdd, stdBasis]
          rw [hsum, if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.one_ne_zero)]
          dsimp only
          rw [if_neg Nat.one_ne_zero, neg_mul, neg_add_cancel, mul_zero, mul_zero]
      rwa [heq] at hscaled
    have hv_e1 : W.mem (vecScale (v ⟨1, by decide⟩) (stdBasis (K := K) (d := 2) ⟨1, by decide⟩)) := by
      have hcomb := W.add_mem _ _ (W.smul_mem i _ hvW) (W.smul_mem (-1) _ hIv)
      have hscaled := W.smul_mem ((2 : K) * i)⁻¹ _ hcomb
      have heq : vecScale ((2 : K) * i)⁻¹ (vecAdd (vecScale i v) (vecScale (-1) (matVec (mat2 i 0 0 (-i)) v))) =
          vecScale (v ⟨1, by decide⟩) (stdBasis (K := K) (d := 2) ⟨1, by decide⟩) := by
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ =>
          dsimp only [vecScale, vecAdd, stdBasis]
          rw [hsum, if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.zero_ne_one)]
          dsimp only
          rw [if_pos rfl, neg_mul, one_mul, add_neg_cancel, mul_zero, mul_zero]
        | 1, _ =>
          dsimp only [vecScale, vecAdd, stdBasis]
          rw [hsum, if_pos rfl]
          dsimp only
          rw [if_neg Nat.one_ne_zero, neg_mul, one_mul, neg_mul, neg_neg, ← add_mul, ← two_mul, ← mul_assoc,
            inv_mul_cancel₀ h2i_ne, one_mul, mul_one]
      rwa [heq] at hscaled
    have hboth : W.mem (stdBasis (K := K) (d := 2) ⟨0, by decide⟩) ∧
        W.mem (stdBasis (K := K) (d := 2) ⟨1, by decide⟩) := by
      by_cases h0 : v ⟨0, by decide⟩ ≠ 0
      · have he0 : W.mem (stdBasis (K := K) (d := 2) ⟨0, by decide⟩) := by
          have hs := W.smul_mem (v ⟨0, by decide⟩)⁻¹ _ hv_e0
          have : vecScale (v ⟨0, by decide⟩)⁻¹ (vecScale (v ⟨0, by decide⟩) (stdBasis (K := K) (d := 2) ⟨0, by decide⟩)) =
              stdBasis (K := K) (d := 2) ⟨0, by decide⟩ := by
            funext j; dsimp only [vecScale]; rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
          rwa [this] at hs
        have hJe0 := hW eJ _ he0
        rw [hmatJ] at hJe0
        have he1 : W.mem (stdBasis (K := K) (d := 2) ⟨1, by decide⟩) := by
          have hs := W.smul_mem (-1) _ hJe0
          have : vecScale (-1) (matVec (mat2 0 1 (-1) 0) (stdBasis (K := K) (d := 2) ⟨0, by decide⟩)) =
              stdBasis (K := K) (d := 2) ⟨1, by decide⟩ := by
            funext ⟨j, hj⟩; match j, hj with
            | 0, _ => dsimp only [vecScale, matVec]; rw [finSum_two]; simp [mat2, stdBasis]
            | 1, _ => dsimp only [vecScale, matVec]; rw [finSum_two]; simp [mat2, stdBasis]
          rwa [this] at hs
        exact ⟨he0, he1⟩
      · have h0z : v ⟨0, by decide⟩ = 0 := Classical.not_not.mp h0
        have h1 : v ⟨1, by decide⟩ ≠ 0 := by
          intro h1z; apply hv0; funext ⟨j, hj⟩; match j, hj with
          | 0, _ => exact h0z
          | 1, _ => exact h1z
        have he1 : W.mem (stdBasis (K := K) (d := 2) ⟨1, by decide⟩) := by
          have hs := W.smul_mem (v ⟨1, by decide⟩)⁻¹ _ hv_e1
          have : vecScale (v ⟨1, by decide⟩)⁻¹ (vecScale (v ⟨1, by decide⟩) (stdBasis (K := K) (d := 2) ⟨1, by decide⟩)) =
              stdBasis (K := K) (d := 2) ⟨1, by decide⟩ := by
            funext j; dsimp only [vecScale]; rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
          rwa [this] at hs
        have hJe1 := hW eJ _ he1
        rw [hmatJ] at hJe1
        have he0 : W.mem (stdBasis (K := K) (d := 2) ⟨0, by decide⟩) := by
          have : matVec (mat2 0 1 (-1) 0) (stdBasis (K := K) (d := 2) ⟨1, by decide⟩) =
              stdBasis (K := K) (d := 2) ⟨0, by decide⟩ := by
            funext ⟨j, hj⟩; match j, hj with
            | 0, _ => dsimp only [matVec]; rw [finSum_two]; simp [mat2, stdBasis]
            | 1, _ => dsimp only [matVec]; rw [finSum_two]; simp [mat2, stdBasis]
          rwa [this] at hJe1
        exact ⟨he0, he1⟩
    intro u
    have hu : u = vecAdd (vecScale (u ⟨0, by decide⟩) (stdBasis (K := K) (d := 2) ⟨0, by decide⟩))
        (vecScale (u ⟨1, by decide⟩) (stdBasis (K := K) (d := 2) ⟨1, by decide⟩)) := by
      funext ⟨j, hj⟩; match j, hj with
      | 0, _ => simp [vecAdd, vecScale, stdBasis]
      | 1, _ => simp [vecAdd, vecScale, stdBasis]
    rw [hu]
    exact W.add_mem _ _ (W.smul_mem _ _ hboth.1) (W.smul_mem _ _ hboth.2)
  · left
    intro v hv
    by_contra hv0
    exact hne ⟨v, hv, hv0⟩

private theorem sl23_not_mgroup {K : Type} [Field K] (hK : IsAlgClosedChar0 K) :
    ¬ IsMGroup K sl23Grp := by
  intro hM
  rcases exists_sqrt_neg_one hK with ⟨i, hi⟩
  have h2 := two_ne_zero_of_char0 hK
  rcases part1_irred_index sl23Grp (sl23Rep2 hi h2) hM (sl23Rep2_irred hi h2) with ⟨H, hT⟩
  exact sl23_no_index2 H hT

-- 6.5: Upper bound — explicit M-group of order 16 * 24 = 384 containing SL(2,3)

private def m384SignSum (f₁ f₂ : Fin 3 → Fin 4) (r₁ : Fin 3) : Fin 2 :=
  fin2Add (fin2Add (q8Sign (f₁ ⟨0, by decide⟩) (f₂ (c3Grp.mul (c3Grp.inv r₁) ⟨0, by decide⟩)))
                   (q8Sign (f₁ ⟨1, by decide⟩) (f₂ (c3Grp.mul (c3Grp.inv r₁) ⟨1, by decide⟩))))
          (q8Sign (f₁ ⟨2, by decide⟩) (f₂ (c3Grp.mul (c3Grp.inv r₁) ⟨2, by decide⟩)))

private def m384SignInv (f : Fin 3 → Fin 4) : Fin 2 :=
  fin2Add (fin2Add (q8Sign (f ⟨0, by decide⟩) (f ⟨0, by decide⟩))
                   (q8Sign (f ⟨1, by decide⟩) (f ⟨1, by decide⟩)))
          (q8Sign (f ⟨2, by decide⟩) (f ⟨2, by decide⟩))

private theorem fin2Add_shift_sum (g : Fin 3 → Fin 2) (r : Fin 3) :
    fin2Add (fin2Add (g (c3Grp.mul r ⟨0, by decide⟩)) (g (c3Grp.mul r ⟨1, by decide⟩)))
            (g (c3Grp.mul r ⟨2, by decide⟩)) =
    fin2Add (fin2Add (g ⟨0, by decide⟩) (g ⟨1, by decide⟩)) (g ⟨2, by decide⟩) := by
  rcases r with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ => rfl
  | 1, _ =>
    have h0 : c3Grp.mul ⟨1, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
    have h1 : c3Grp.mul ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨2, by decide⟩ := rfl
    have h2 : c3Grp.mul ⟨1, by decide⟩ ⟨2, by decide⟩ = ⟨0, by decide⟩ := rfl
    rw [h0, h1, h2, fin2Add_comm, ← fin2Add_assoc]
  | 2, _ =>
    have h0 : c3Grp.mul ⟨2, by decide⟩ ⟨0, by decide⟩ = ⟨2, by decide⟩ := rfl
    have h1 : c3Grp.mul ⟨2, by decide⟩ ⟨1, by decide⟩ = ⟨0, by decide⟩ := rfl
    have h2 : c3Grp.mul ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨1, by decide⟩ := rfl
    rw [h0, h1, h2, fin2Add_assoc, fin2Add_comm]

private theorem fin2Add_sum3_add_aux : ∀ a0 b0 a1 b1 a2 b2 : Fin 2,
    fin2Add (fin2Add (fin2Add a0 b0) (fin2Add a1 b1)) (fin2Add a2 b2) =
    fin2Add (fin2Add (fin2Add a0 a1) a2) (fin2Add (fin2Add b0 b1) b2) := by
  decide

private theorem fin2Add_sum3_add (g h : Fin 3 → Fin 2) :
    fin2Add (fin2Add (fin2Add (g ⟨0, by decide⟩) (h ⟨0, by decide⟩))
                     (fin2Add (g ⟨1, by decide⟩) (h ⟨1, by decide⟩)))
            (fin2Add (g ⟨2, by decide⟩) (h ⟨2, by decide⟩)) =
    fin2Add (fin2Add (fin2Add (g ⟨0, by decide⟩) (g ⟨1, by decide⟩)) (g ⟨2, by decide⟩))
            (fin2Add (fin2Add (h ⟨0, by decide⟩) (h ⟨1, by decide⟩)) (h ⟨2, by decide⟩)) :=
  fin2Add_sum3_add_aux _ _ _ _ _ _

private theorem fin2Add_five_eq : ∀ sa sb sc x y z w : Fin 2,
    fin2Add x y = fin2Add z w →
    fin2Add (fin2Add (fin2Add (fin2Add sa sb) x) sc) y =
    fin2Add (fin2Add sa (fin2Add (fin2Add sb sc) z)) w := by
  decide

private def m384Grp : FinGrp (Fin 2 × (Fin 3 → Fin 4) × Fin 3) (16 * 24) where
  one := (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩)
  mul a b :=
    (fin2Add (fin2Add a.1 b.1) (m384SignSum a.2.1 b.2.1 a.2.2),
     fun x => q8Xor (a.2.1 x) (b.2.1 (c3Grp.mul (c3Grp.inv a.2.2) x)),
     c3Grp.mul a.2.2 b.2.2)
  inv a :=
    (fin2Add a.1 (m384SignInv a.2.1),
     fun x => a.2.1 (c3Grp.mul a.2.2 x),
     c3Grp.inv a.2.2)
  mul_assoc a b c := by
    rcases a with ⟨sa, fa, ra⟩; rcases b with ⟨sb, fb, rb⟩; rcases c with ⟨sc, fc, rc⟩
    apply Prod.ext
    · dsimp only
      have hinv : c3Grp.inv (c3Grp.mul ra rb) = c3Grp.mul (c3Grp.inv rb) (c3Grp.inv ra) :=
        grp_inv_mul c3Grp ra rb
      have hshift : m384SignSum fb fc rb =
          fin2Add (fin2Add (q8Sign (fb (c3Grp.mul (c3Grp.inv ra) ⟨0, by decide⟩))
                                   (fc (c3Grp.mul (c3Grp.inv (c3Grp.mul ra rb)) ⟨0, by decide⟩)))
                           (q8Sign (fb (c3Grp.mul (c3Grp.inv ra) ⟨1, by decide⟩))
                                   (fc (c3Grp.mul (c3Grp.inv (c3Grp.mul ra rb)) ⟨1, by decide⟩))))
                  (q8Sign (fb (c3Grp.mul (c3Grp.inv ra) ⟨2, by decide⟩))
                          (fc (c3Grp.mul (c3Grp.inv (c3Grp.mul ra rb)) ⟨2, by decide⟩))) := by
        let g : Fin 3 → Fin 2 := fun x => q8Sign (fb x) (fc (c3Grp.mul (c3Grp.inv rb) x))
        have hs := (fin2Add_shift_sum g (c3Grp.inv ra)).symm
        dsimp only [g] at hs
        rw [hinv]
        have ha : ∀ x : Fin 3, c3Grp.mul (c3Grp.inv rb) (c3Grp.mul (c3Grp.inv ra) x) =
            c3Grp.mul (c3Grp.mul (c3Grp.inv rb) (c3Grp.inv ra)) x := fun x => (c3Grp.mul_assoc _ _ _).symm
        dsimp only [m384SignSum]
        rw [hs, ha ⟨0, by decide⟩, ha ⟨1, by decide⟩, ha ⟨2, by decide⟩]
      have hcoc3 : fin2Add (m384SignSum fa fb ra)
          (m384SignSum (fun x => q8Xor (fa x) (fb (c3Grp.mul (c3Grp.inv ra) x))) fc (c3Grp.mul ra rb)) =
          fin2Add (m384SignSum fb fc rb)
          (m384SignSum fa (fun x => q8Xor (fb x) (fc (c3Grp.mul (c3Grp.inv rb) x))) ra) := by
        rw [hshift]
        let g1 : Fin 3 → Fin 2 := fun x => q8Sign (fa x) (fb (c3Grp.mul (c3Grp.inv ra) x))
        let h1 : Fin 3 → Fin 2 := fun x =>
          q8Sign (q8Xor (fa x) (fb (c3Grp.mul (c3Grp.inv ra) x)))
                 (fc (c3Grp.mul (c3Grp.inv (c3Grp.mul ra rb)) x))
        let g2 : Fin 3 → Fin 2 := fun x =>
          q8Sign (fb (c3Grp.mul (c3Grp.inv ra) x))
                 (fc (c3Grp.mul (c3Grp.inv (c3Grp.mul ra rb)) x))
        let h2 : Fin 3 → Fin 2 := fun x =>
          q8Sign (fa x) (q8Xor (fb (c3Grp.mul (c3Grp.inv ra) x))
                               (fc (c3Grp.mul (c3Grp.inv rb) (c3Grp.mul (c3Grp.inv ra) x))))
        change fin2Add (fin2Add (fin2Add (g1 ⟨0, by decide⟩) (g1 ⟨1, by decide⟩)) (g1 ⟨2, by decide⟩))
                       (fin2Add (fin2Add (h1 ⟨0, by decide⟩) (h1 ⟨1, by decide⟩)) (h1 ⟨2, by decide⟩)) =
               fin2Add (fin2Add (fin2Add (g2 ⟨0, by decide⟩) (g2 ⟨1, by decide⟩)) (g2 ⟨2, by decide⟩))
                       (fin2Add (fin2Add (h2 ⟨0, by decide⟩) (h2 ⟨1, by decide⟩)) (h2 ⟨2, by decide⟩))
        rw [← fin2Add_sum3_add g1 h1, ← fin2Add_sum3_add g2 h2]
        have hterm : ∀ x : Fin 3, fin2Add (g1 x) (h1 x) = fin2Add (g2 x) (h2 x) := fun x => by
          dsimp only [g1, h1, g2, h2]
          rw [hinv, c3Grp.mul_assoc]
          exact q8Sign_cocycle (fa x) (fb (c3Grp.mul (c3Grp.inv ra) x))
            (fc (c3Grp.mul (c3Grp.inv rb) (c3Grp.mul (c3Grp.inv ra) x)))
        rw [hterm ⟨0, by decide⟩, hterm ⟨1, by decide⟩, hterm ⟨2, by decide⟩]
      exact fin2Add_five_eq sa sb sc _ _ _ _ hcoc3
    · apply Prod.ext
      · funext x; dsimp only
        rw [grp_inv_mul c3Grp ra rb, c3Grp.mul_assoc, q8Xor_assoc]
      · exact c3Grp.mul_assoc ra rb rc
  one_mul a := by
    rcases a with ⟨sa, fa, ra⟩
    apply Prod.ext
    · dsimp only [m384SignSum]
      have hz : ∀ b : Fin 4, q8Sign ⟨0, by decide⟩ b = ⟨0, by decide⟩ := by decide
      rw [hz, hz, hz, fin2Add_zero, fin2Add_zero, zero_fin2Add, fin2Add_zero]
    · apply Prod.ext
      · funext x; dsimp only
        have h0 : c3Grp.inv ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
        have h1 : c3Grp.mul ⟨0, by decide⟩ x = x := c3Grp.one_mul x
        rw [h0, h1]; rfl
      · exact c3Grp.one_mul ra
  mul_one a := by
    rcases a with ⟨sa, fa, ra⟩
    apply Prod.ext
    · dsimp only [m384SignSum]
      have hz : ∀ b : Fin 4, q8Sign b ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      rw [hz, hz, hz, fin2Add_zero, fin2Add_zero, fin2Add_zero, fin2Add_zero]
    · apply Prod.ext
      · funext x; dsimp only
        have hx : ∀ b : Fin 4, q8Xor b ⟨0, by decide⟩ = b := by decide
        exact hx (fa x)
      · exact c3Grp.mul_one ra
  mul_left_inv a := by
    rcases a with ⟨sa, fa, ra⟩
    apply Prod.ext
    · dsimp only
      have hss : m384SignSum (fun x => fa (c3Grp.mul ra x)) fa (c3Grp.inv ra) = m384SignInv fa := by
        let g : Fin 3 → Fin 2 := fun x => q8Sign (fa x) (fa x)
        have hs := fin2Add_shift_sum g ra
        dsimp only [g] at hs
        dsimp only [m384SignSum, m384SignInv]
        have hinv : c3Grp.inv (c3Grp.inv ra) = ra := grp_inv_inv c3Grp ra
        rw [hinv]; exact hs
      rw [hss, fin2Add_comm (fin2Add sa (m384SignInv fa)) sa, ← fin2Add_assoc sa sa, fin2Add_self,
        zero_fin2Add, fin2Add_self]
    · apply Prod.ext
      · funext x; dsimp only
        rw [grp_inv_inv c3Grp ra]
        have hx : ∀ b : Fin 4, q8Xor b b = ⟨0, by decide⟩ := by decide
        exact hx (fa (c3Grp.mul ra x))
      · exact c3Grp.mul_left_inv ra
  mul_right_inv a := by
    rcases a with ⟨sa, fa, ra⟩
    apply Prod.ext
    · dsimp only
      have hss : m384SignSum fa (fun x => fa (c3Grp.mul ra x)) ra = m384SignInv fa := by
        dsimp only [m384SignSum, m384SignInv]
        have hcancel : ∀ x : Fin 3, c3Grp.mul ra (c3Grp.mul (c3Grp.inv ra) x) = x := fun x => by
          rw [← c3Grp.mul_assoc, c3Grp.mul_right_inv, c3Grp.one_mul]
        rw [hcancel ⟨0, by decide⟩, hcancel ⟨1, by decide⟩, hcancel ⟨2, by decide⟩]
      rw [hss, ← fin2Add_assoc sa sa, fin2Add_self, zero_fin2Add, fin2Add_self]
    · apply Prod.ext
      · funext x; dsimp only
        rw [← c3Grp.mul_assoc, c3Grp.mul_right_inv, c3Grp.one_mul]
        have hx : ∀ b : Fin 4, q8Xor b b = ⟨0, by decide⟩ := by decide
        exact hx (fa x)
      · exact c3Grp.mul_right_inv ra
  toFin a :=
    ⟨a.1.1 + 2 * ((a.2.1 ⟨0, by decide⟩).1 + 4 * ((a.2.1 ⟨1, by decide⟩).1 +
      4 * ((a.2.1 ⟨2, by decide⟩).1 + 4 * a.2.2.1))), by
      have h1 := a.1.2
      have h2 := (a.2.1 ⟨0, by decide⟩).2
      have h3 := (a.2.1 ⟨1, by decide⟩).2
      have h4 := (a.2.1 ⟨2, by decide⟩).2
      have h5 := a.2.2.2
      omega⟩
  ofFin i :=
    (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩,
     fun x => match x.1 with
       | 0 => ⟨(i.1 / 2) % 4, Nat.mod_lt _ (by decide)⟩
       | 1 => ⟨(i.1 / 8) % 4, Nat.mod_lt _ (by decide)⟩
       | _ => ⟨(i.1 / 32) % 4, Nat.mod_lt _ (by decide)⟩,
     ⟨i.1 / 128, by have := i.2; omega⟩)
  toFin_ofFin i := by
    apply Fin.ext; dsimp only
    have hm0 : i.1 % 2 + 2 * (i.1 / 2) = i.1 := Nat.mod_add_div i.1 2
    have hm1 : (i.1 / 2) % 4 + 4 * (i.1 / 8) = i.1 / 2 := by
      rw [← Nat.div_div_eq_div_mul i.1 2 4]; exact Nat.mod_add_div (i.1 / 2) 4
    have hm2 : (i.1 / 8) % 4 + 4 * (i.1 / 32) = i.1 / 8 := by
      rw [← Nat.div_div_eq_div_mul i.1 8 4]; exact Nat.mod_add_div (i.1 / 8) 4
    have hm3 : (i.1 / 32) % 4 + 4 * (i.1 / 128) = i.1 / 32 := by
      rw [← Nat.div_div_eq_div_mul i.1 32 4]; exact Nat.mod_add_div (i.1 / 32) 4
    change i.1 % 2 + 2 * ((i.1 / 2) % 4 + 4 * ((i.1 / 8) % 4 + 4 * ((i.1 / 32) % 4 + 4 * (i.1 / 128)))) = i.1
    rw [hm3, hm2, hm1, hm0]
  ofFin_toFin a := by
    rcases a with ⟨sa, fa, ra⟩
    have h1 := sa.2
    have h2 := (fa ⟨0, by decide⟩).2
    have h3 := (fa ⟨1, by decide⟩).2
    have h4 := (fa ⟨2, by decide⟩).2
    have h5 := ra.2
    let n := sa.1 + 2 * ((fa ⟨0, by decide⟩).1 + 4 * ((fa ⟨1, by decide⟩).1 +
      4 * ((fa ⟨2, by decide⟩).1 + 4 * ra.1)))
    have hd2 : n / 2 = (fa ⟨0, by decide⟩).1 + 4 * ((fa ⟨1, by decide⟩).1 +
      4 * ((fa ⟨2, by decide⟩).1 + 4 * ra.1)) := by dsimp only [n]; omega
    have hd8 : n / 8 = (fa ⟨1, by decide⟩).1 + 4 * ((fa ⟨2, by decide⟩).1 + 4 * ra.1) := by
      dsimp only [n]; omega
    have hd32 : n / 32 = (fa ⟨2, by decide⟩).1 + 4 * ra.1 := by dsimp only [n]; omega
    have hd128 : n / 128 = ra.1 := by dsimp only [n]; omega
    apply Prod.ext
    · apply Fin.ext; dsimp only; omega
    · apply Prod.ext
      · funext ⟨xv, hxv⟩
        match xv, hxv with
        | 0, _ => apply Fin.ext; change (n / 2) % 4 = (fa ⟨0, by decide⟩).1; rw [hd2]; omega
        | 1, _ => apply Fin.ext; change (n / 8) % 4 = (fa ⟨1, by decide⟩).1; rw [hd8]; omega
        | 2, _ => apply Fin.ext; change (n / 32) % 4 = (fa ⟨2, by decide⟩).1; rw [hd32]; omega
      · apply Fin.ext; change n / 128 = ra.1; exact hd128

private def q8RepFn (i : Fin 2) : Fin 2 × Fin 4 :=
  if i.1 = 0 then (⟨0, by decide⟩, ⟨0, by decide⟩) else (⟨0, by decide⟩, ⟨2, by decide⟩)

private theorem q8_trans_idx : ∀ (i : Fin 2) (sh : Fin 2) (bh : Fin 4), bh.1 < 2 →
    (⟨(q8Grp.mul (q8RepFn i) (sh, bh)).2.1 / 2, by omega⟩ : Fin 2) = i := by
  decide

private theorem q8_is_mgroup {K : Type} [Field K] (hK : IsAlgClosedChar0 K) :
    IsMGroup K q8Grp := by
  let A : Subgroup q8Grp :=
    { mem := fun q => q.2.1 < 2
      one_mem := by decide
      mul_mem := by
        have hall : ∀ (sa sb : Fin 2) (ba bb : Fin 4), ba.1 < 2 → bb.1 < 2 → (q8Grp.mul (sa, ba) (sb, bb)).2.1 < 2 := by
          decide
        intro a b; exact hall a.1 b.1 a.2 b.2
      inv_mem := fun _ ha => ha }
  have hnorm : IsNormal A := by
    have hall : ∀ (sg sh : Fin 2) (bg bh : Fin 4), bh.1 < 2 →
        (q8Grp.mul (q8Grp.mul (sg, bg) (sh, bh)) (q8Grp.inv (sg, bg))).2.1 < 2 := by decide
    intro g h; exact hall g.1 h.1 g.2 h.2
  have hab : ∀ a b : Fin 2 × Fin 4, A.mem a → A.mem b → q8Grp.mul a b = q8Grp.mul b a := by
    have hall : ∀ (sa sb : Fin 2) (ba bb : Fin 4), ba.1 < 2 → bb.1 < 2 →
        q8Grp.mul (sa, ba) (sb, bb) = q8Grp.mul (sb, bb) (sa, ba) := by decide
    intro a b; exact hall a.1 b.1 a.2 b.2
  let T : Transversal A 2 :=
    { rep := q8RepFn
      idx := fun q => ⟨q.2.1 / 2, by omega⟩
      sub := fun q => q8Grp.mul (q8Grp.inv (q8RepFn ⟨q.2.1 / 2, by omega⟩)) q
      sub_mem := by
        have hall : ∀ (sq : Fin 2) (bq : Fin 4),
            (q8Grp.mul (q8Grp.inv (q8RepFn ⟨bq.1 / 2, by omega⟩)) (sq, bq)).2.1 < 2 := by decide
        intro q; exact hall q.1 q.2
      decomp := fun q => by
        rw [← q8Grp.mul_assoc, q8Grp.mul_right_inv, q8Grp.one_mul]
      unique := fun i h hh => by
        have hi := q8_trans_idx i h.1 h.2 hh
        refine ⟨hi, ?_⟩
        rw [hi, ← q8Grp.mul_assoc, q8Grp.mul_left_inv, q8Grp.one_mul] }
  exact part1_abelian_prime_index hK q8Grp A isPrime_2 hnorm hab ⟨T⟩

private theorem m384_is_mgroup {K : Type} [Field K] (hK : IsAlgClosedChar0 K) :
    IsMGroup K m384Grp := by
  have hW : IsMGroup K (wreathGrp q8Grp (cyclicGrp 3 (Nat.le_trans (by decide) isPrime_3.1))) :=
    part1_wreath_prime hK q8Grp isPrime_3 (q8_is_mgroup hK)
  let π : GrpHom (wreathGrp q8Grp (cyclicGrp 3 (Nat.le_trans (by decide) isPrime_3.1))) m384Grp :=
    { toFun := fun p =>
        (fin2Add (fin2Add (p.1 ⟨0, by decide⟩).1 (p.1 ⟨1, by decide⟩).1) (p.1 ⟨2, by decide⟩).1,
         fun x => (p.1 x).2,
         p.2)
      map_one := by
        apply Prod.ext
        · decide
        · exact Prod.ext rfl rfl
      map_mul := fun a b => by
        apply Prod.ext
        · let g1 : Fin 3 → Fin 2 := fun x => (a.1 x).1
          let g2 : Fin 3 → Fin 2 := fun x => (b.1 (c3Grp.mul (c3Grp.inv a.2) x)).1
          let g3 : Fin 3 → Fin 2 := fun x => q8Sign (a.1 x).2 (b.1 (c3Grp.mul (c3Grp.inv a.2) x)).2
          have hsh : fin2Add (fin2Add (g2 ⟨0, by decide⟩) (g2 ⟨1, by decide⟩)) (g2 ⟨2, by decide⟩) =
              fin2Add (fin2Add (b.1 ⟨0, by decide⟩).1 (b.1 ⟨1, by decide⟩).1) (b.1 ⟨2, by decide⟩).1 :=
            fin2Add_shift_sum (fun x => (b.1 x).1) (c3Grp.inv a.2)
          change fin2Add (fin2Add (fin2Add (fin2Add (g1 ⟨0, by decide⟩) (g2 ⟨0, by decide⟩)) (g3 ⟨0, by decide⟩))
                                  (fin2Add (fin2Add (g1 ⟨1, by decide⟩) (g2 ⟨1, by decide⟩)) (g3 ⟨1, by decide⟩)))
                         (fin2Add (fin2Add (g1 ⟨2, by decide⟩) (g2 ⟨2, by decide⟩)) (g3 ⟨2, by decide⟩)) =
                 fin2Add (fin2Add (fin2Add (fin2Add (g1 ⟨0, by decide⟩) (g1 ⟨1, by decide⟩)) (g1 ⟨2, by decide⟩))
                                  (fin2Add (fin2Add (b.1 ⟨0, by decide⟩).1 (b.1 ⟨1, by decide⟩).1) (b.1 ⟨2, by decide⟩).1))
                         (fin2Add (fin2Add (g3 ⟨0, by decide⟩) (g3 ⟨1, by decide⟩)) (g3 ⟨2, by decide⟩))
          rw [fin2Add_sum3_add (fun x => fin2Add (g1 x) (g2 x)) g3,
              fin2Add_sum3_add g1 g2, hsh]
        · exact Prod.ext rfl rfl }
  have hsurj : IsGrpSurj π := by
    rintro ⟨s, f, r⟩
    refine ⟨(fun x => if x.1 = 0 then (s, f x) else (⟨0, by decide⟩, f x), r), ?_⟩
    apply Prod.ext
    · change fin2Add (fin2Add s ⟨0, by decide⟩) ⟨0, by decide⟩ = s
      rw [fin2Add_zero, fin2Add_zero]
    · apply Prod.ext
      · funext ⟨xv, hxv⟩; match xv, hxv with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      · rfl
  exact part1_quotient _ m384Grp π hsurj hW

private theorem sl23_upper_bound {K : Type} [Field K] (hK : IsAlgClosedChar0 K) :
    ∃ (M : Type) (grpM : FinGrp M (16 * 24)) (f : GrpHom sl23Grp grpM),
      IsMGroup K grpM ∧ IsGrpEmbed f := by
  let f : GrpHom sl23Grp m384Grp :=
    { toFun := fun g =>
        let p := fromSL23 g
        (p.1.1, fun y => q8Act (c3Grp.inv y) p.1.2, p.2)
      map_one := by
        dsimp only
        rw [fromSL23_one]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · funext y
            have hall : ∀ y : Fin 3, q8Act (c3Grp.inv y) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
            exact hall y
          · rfl
      map_mul := fun g h => by
        dsimp only
        rw [fromSL23_mul]
        dsimp only [q8C3Mul, q8Grp, q8Aut, m384Grp]
        have hact_shift : ∀ (r₁ y : Fin 3) (b₂ : Fin 4),
            q8Act (c3Grp.inv (c3Grp.mul (c3Grp.inv r₁) y)) b₂ = q8Act (c3Grp.inv y) (q8Act r₁ b₂) := by
          intro r₁ y b₂
          rw [grp_inv_mul c3Grp, grp_inv_inv c3Grp, q8Act_mul]
        apply Prod.ext
        · change fin2Add (fin2Add (fromSL23 g).1.1 (fromSL23 h).1.1) (q8Sign (fromSL23 g).1.2 (q8Act (fromSL23 g).2 (fromSL23 h).1.2)) =
            fin2Add (fin2Add (fromSL23 g).1.1 (fromSL23 h).1.1)
              (fin2Add (fin2Add (q8Sign (q8Act (c3Grp.inv ⟨0, by decide⟩) (fromSL23 g).1.2)
                                        (q8Act (c3Grp.inv (c3Grp.mul (c3Grp.inv (fromSL23 g).2) ⟨0, by decide⟩)) (fromSL23 h).1.2))
                                (q8Sign (q8Act (c3Grp.inv ⟨1, by decide⟩) (fromSL23 g).1.2)
                                        (q8Act (c3Grp.inv (c3Grp.mul (c3Grp.inv (fromSL23 g).2) ⟨1, by decide⟩)) (fromSL23 h).1.2)))
                       (q8Sign (q8Act (c3Grp.inv ⟨2, by decide⟩) (fromSL23 g).1.2)
                               (q8Act (c3Grp.inv (c3Grp.mul (c3Grp.inv (fromSL23 g).2) ⟨2, by decide⟩)) (fromSL23 h).1.2)))
          rw [hact_shift, hact_shift, hact_shift, q8Act_sign, q8Act_sign, q8Act_sign, fin2Add_triple]
        · apply Prod.ext
          · funext y
            change q8Act (c3Grp.inv y) (q8Xor (fromSL23 g).1.2 (q8Act (fromSL23 g).2 (fromSL23 h).1.2)) =
              q8Xor (q8Act (c3Grp.inv y) (fromSL23 g).1.2)
                (q8Act (c3Grp.inv (c3Grp.mul (c3Grp.inv (fromSL23 g).2) y)) (fromSL23 h).1.2)
            rw [hact_shift, q8Act_xor]
          · rfl }
  have hinj : IsGrpEmbed f := by
    intro g₁ g₂ heq
    have hs : (fromSL23 g₁).1.1 = (fromSL23 g₂).1.1 := (Prod.mk.inj heq).1
    have hf := congrFun (Prod.mk.inj (Prod.mk.inj heq).2).1 ⟨0, by decide⟩
    have hb : (fromSL23 g₁).1.2 = (fromSL23 g₂).1.2 := by
      have h0 : c3Grp.inv ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      rw [h0, q8Act_zero, q8Act_zero] at hf; exact hf
    have hr : (fromSL23 g₁).2 = (fromSL23 g₂).2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hp : fromSL23 g₁ = fromSL23 g₂ := Prod.ext (Prod.ext hs hb) hr
    rw [← toSL23_fromSL23 g₁, ← toSL23_fromSL23 g₂, hp]
  exact ⟨Fin 2 × (Fin 3 → Fin 4) × Fin 3, m384Grp, f, m384_is_mgroup hK, hinj⟩


-- 6.6: Lower bound — any M-group containing SL(2,3) has order ≥ 4 * 24 = 96

private def det2 {K : Type} [Field K] (A : Mat K 2) : K :=
  A ⟨0, by decide⟩ ⟨0, by decide⟩ * A ⟨1, by decide⟩ ⟨1, by decide⟩ -
  A ⟨0, by decide⟩ ⟨1, by decide⟩ * A ⟨1, by decide⟩ ⟨0, by decide⟩

private theorem det2_mat2 {K : Type} [Field K] (a b c d : K) :
    det2 (mat2 a b c d) = a * d - b * c := rfl

private theorem det2_mul {K : Type} [Field K] (A B : Mat K 2) :
    det2 (matMul A B) = det2 A * det2 B := by
  let a := A ⟨0, by decide⟩ ⟨0, by decide⟩
  let b := A ⟨0, by decide⟩ ⟨1, by decide⟩
  let c := A ⟨1, by decide⟩ ⟨0, by decide⟩
  let d := A ⟨1, by decide⟩ ⟨1, by decide⟩
  let e := B ⟨0, by decide⟩ ⟨0, by decide⟩
  let f := B ⟨0, by decide⟩ ⟨1, by decide⟩
  let g := B ⟨1, by decide⟩ ⟨0, by decide⟩
  let h := B ⟨1, by decide⟩ ⟨1, by decide⟩
  have hA : A = mat2 a b c d := by
    funext ⟨r, hr⟩ ⟨j, hj⟩; match r, hr, j, hj with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl
  have hB : B = mat2 e f g h := by
    funext ⟨r, hr⟩ ⟨j, hj⟩; match r, hr, j, hj with
    | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl
  rw [hA, hB, mat2_mul, det2_mat2, det2_mat2, det2_mat2]
  have h1 : (a * e + b * g) * (c * f + d * h) =
      a * e * (c * f) + a * e * (d * h) + (b * g * (c * f) + b * g * (d * h)) := by
    rw [add_mul, mul_add, mul_add]
  have h2 : (a * f + b * h) * (c * e + d * g) =
      a * f * (c * e) + a * f * (d * g) + (b * h * (c * e) + b * h * (d * g)) := by
    rw [add_mul, mul_add, mul_add]
  have heq1 : a * e * (c * f) = a * f * (c * e) := by
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have heq2 : b * g * (d * h) = b * h * (d * g) := by
    simp only [mul_left_comm, mul_comm]
  have heq3 : a * e * (d * h) = a * d * (e * h) := by
    rw [mul_assoc, mul_assoc, mul_left_comm e d h]
  have heq4 : b * g * (c * f) = b * c * (f * g) := by
    rw [mul_assoc, mul_assoc, mul_left_comm g c f, mul_comm g f]
  have heq5 : a * f * (d * g) = a * d * (f * g) := by
    rw [mul_assoc, mul_assoc, mul_left_comm f d g]
  have heq6 : b * h * (c * e) = b * c * (e * h) := by
    rw [mul_assoc, mul_assoc, mul_left_comm h c e, mul_comm h e]
  rw [h1, h2, heq1, heq2, heq3, heq4, heq5, heq6]
  rw [sub_mul, mul_sub, mul_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    neg_add, neg_add, neg_add, neg_add, neg_neg]
  have hcancel : ∀ x y z w u v : K,
      x + y + (z + w) + (-x + -u + (-v + -w)) = y + -u + (-v + z) := fun x y z w u v => by
    calc x + y + (z + w) + (-x + -u + (-v + -w))
        = (x + -x) + (w + -w) + (y + -u + (-v + z)) := by
          simp only [add_assoc, add_left_comm, add_comm]
      _ = y + -u + (-v + z) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
  exact hcancel _ _ _ _ _ _

private theorem det2_scale {K : Type} [Field K] (c : K) (A : Mat K 2) :
    det2 (matScale c A) = c * c * det2 A := by
  dsimp only [det2, matScale]
  rw [mul_mul_mul_comm c _ c _, mul_mul_mul_comm c _ c _, ← mul_sub]

private theorem det2_sl23Rep2 {K : Type} [Field K] {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (g : SL23Elem) : det2 ((sl23Rep2 hi h2).mat g) = 1 := by
  dsimp only [sl23Rep2]
  rw [det2_mul]
  have hq : ∀ q : Fin 2 × Fin 4, det2 (q8Mat i q) = 1 := by
    rintro ⟨⟨s, hs⟩, ⟨b, hb⟩⟩
    have hbasis : det2 (q8BasisMat i ⟨b, hb⟩) = 1 := by
      match b, hb with
      | 0, _ => change det2 (mat2 1 0 0 1) = 1; rw [det2_mat2]; simp
      | 1, _ => change det2 (mat2 i 0 0 (-i)) = 1; rw [det2_mat2]; simp [hi]
      | 2, _ => change det2 (mat2 0 1 (-1) 0) = 1; rw [det2_mat2]; simp
      | 3, _ => change det2 (mat2 0 i i 0) = 1; rw [det2_mat2]; simp [hi]
    dsimp only [q8Mat]
    match s, hs with
    | 0, _ => simp only [↓reduceIte]; exact hbasis
    | 1, _ => simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [det2_scale, hbasis]; simp
  have ht : det2 (tMat i) = 1 := by
    dsimp only [tMat]
    rw [det2_mat2, quarter_mul, quarter_mul, ← mul_sub]
    have h1 : (-1 - i) * (-1 + i) = 2 := by
      rw [sub_mul, neg_mul, one_mul, mul_add, mul_neg, mul_one, hi,
        sub_eq_add_neg, neg_add, neg_neg, neg_add, neg_neg,
        add_assoc 1 (-i), ← add_assoc (-i) i, neg_add_cancel, zero_add, neg_neg, one_add_one_eq_two]
    have h2' : (-1 - i) * (1 - i) = -(2 : K) := by
      rw [sub_mul, neg_mul, one_mul, mul_sub, mul_one, hi, sub_neg_eq_add,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add,
        add_assoc (-1) i, ← add_assoc i (-i), add_neg_cancel, zero_add, ← neg_add, one_add_one_eq_two]
    rw [h1, h2', sub_neg_eq_add, ← two_mul, mul_assoc, ← mul_assoc ((2 : K))⁻¹ (2 : K),
      inv_mul_cancel₀ h2, one_mul, inv_mul_cancel₀ h2]
  have htr : ∀ r : Fin 3, det2 (tPowMat i r) = 1 := by
    rintro ⟨r, hr⟩
    match r, hr with
    | 0, _ => change det2 (mat2 1 0 0 1) = 1; rw [det2_mat2]; simp
    | 1, _ => exact ht
    | 2, _ => change det2 (tMat2 i) = 1; rw [← tMat_mul_tMat hi h2, det2_mul, ht, one_mul]
  rw [hq, htr, one_mul]

private theorem sl23_unique_ord2 (g : SL23Elem) (hne : g ≠ sl23Grp.one)
    (hsq : sl23Grp.mul g g = sl23Grp.one) :
    g = toSL23 ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩) := by
  rw [← toSL23_fromSL23 g]
  have hall : allQ8C3.all (fun x =>
      decide (x = ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩) ∨
              q8C3Mul x x ≠ ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩) ∨
              x = ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩))) = true := by decide
  have hx := of_decide_eq_true (List.all_eq_true.mp hall (fromSL23 g) (mem_allQ8C3 (fromSL23 g)))
  rcases hx with h0 | hnsq | hni
  · exfalso; apply hne
    rw [← toSL23_fromSL23 g, h0, toSL23_one]
  · exfalso; apply hnsq
    have hm := congrArg fromSL23 hsq
    rw [fromSL23_mul, fromSL23_one] at hm
    exact hm
  · rw [hni]

private theorem sl23_aut_conj {K : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {i : K} (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (α : GrpHom sl23Grp sl23Grp) (hα_inj : IsGrpEmbed α) :
    ∃ (P Pinv : Mat K 2),
      matMul P Pinv = matId 2 ∧ matMul Pinv P = matId 2 ∧
      ∀ g : SL23Elem, matMul ((sl23Rep2 hi h2).mat (α.toFun g)) P = matMul P ((sl23Rep2 hi h2).mat g) := by
  let ρ := sl23Rep2 hi h2
  let eNI := toSL23 ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)
  let eI := toSL23 ((⟨0, by decide⟩, ⟨1, by decide⟩), ⟨0, by decide⟩)
  let eJ := toSL23 ((⟨0, by decide⟩, ⟨2, by decide⟩), ⟨0, by decide⟩)
  let eK := toSL23 ((⟨0, by decide⟩, ⟨3, by decide⟩), ⟨0, by decide⟩)
  let eT := toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨1, by decide⟩)
  have hα_NI : α.toFun eNI = eNI := by
    apply sl23_unique_ord2
    · intro h; rw [← α.map_one] at h
      have h1 := hα_inj h
      have : eNI ≠ sl23Grp.one := by intro he; exact absurd (congrArg Subtype.val he) (by decide)
      exact this h1
    · rw [← α.map_mul]
      have hsq : sl23Grp.mul eNI eNI = sl23Grp.one := by apply Subtype.ext; decide
      rw [hsq, α.map_one]
  have hmatNI : ρ.mat eNI = matScale (-1) (matId 2) := by
    dsimp only [ρ, sl23Rep2, eNI]; rw [fromSL23_toSL23]
    change matMul (matScale (-1) (mat2 1 0 0 1)) (mat2 1 0 0 1) = matScale (-1) (matId 2)
    rw [mat2_mul_one]
    funext ⟨r, hr⟩ ⟨c, hc⟩; match r, hr, c, hc with
    | 0, _, 0, _ => simp [matScale, mat2, matId]
    | 0, _, 1, _ => simp [matScale, mat2, matId]
    | 1, _, 0, _ => simp [matScale, mat2, matId]
    | 1, _, 1, _ => simp [matScale, mat2, matId]
  let A := ρ.mat (α.toFun eI)
  let B := ρ.mat (α.toFun eJ)
  have hAsq : matMul A A = matScale (-1) (matId 2) := by
    dsimp only [A]; rw [← ρ.map_mul, ← α.map_mul]
    have hsq : sl23Grp.mul eI eI = eNI := by apply Subtype.ext; decide
    rw [hsq, hα_NI, hmatNI]
  have hBsq : matMul B B = matScale (-1) (matId 2) := by
    dsimp only [B]; rw [← ρ.map_mul, ← α.map_mul]
    have hsq : sl23Grp.mul eJ eJ = eNI := by apply Subtype.ext; decide
    rw [hsq, hα_NI, hmatNI]
  have hAB : matMul A B = matScale (-1) (matMul B A) := by
    dsimp only [A, B]
    have hcomm : sl23Grp.mul eI eJ = sl23Grp.mul eNI (sl23Grp.mul eJ eI) := by apply Subtype.ext; decide
    rw [← ρ.map_mul, ← α.map_mul, hcomm, α.map_mul, α.map_mul, hα_NI, ρ.map_mul, ρ.map_mul,
      hmatNI, matMul_scale_left, matMul_id_left]
  have hnegId_vec : ∀ u : Vec K 2, matVec (matScale (-1) (matId 2)) u = vecScale (-1) u := by
    intro u; funext ⟨j, hj⟩; match j, hj with
    | 0, _ => dsimp only [matVec, vecScale]; rw [finSum_two]; simp [matScale, matId]
    | 1, _ => dsimp only [matVec, vecScale]; rw [finSum_two]; simp [matScale, matId]
  have hBv_ne : ∀ u : Vec K 2, u ≠ vecZero → matVec B u ≠ vecZero := by
    intro u hu hBu
    apply hu
    have h1 : matVec (matMul B B) u = vecZero := by
      rw [matVec_mul, hBu, matVec_zero]
    rw [hBsq, hnegId_vec] at h1
    funext j
    have hj := congrFun h1 j
    dsimp only [vecScale, vecZero] at hj ⊢
    rw [neg_mul, one_mul] at hj
    exact neg_eq_zero.mp hj
  -- Find an i-eigenvector v0 of A
  rcases hK.has_eigenvalue (by decide : 0 < 2) A with ⟨lam, v, hv, heig⟩
  have hlam_sq : lam * lam = -1 := by
    have h1 : matVec (matMul A A) v = vecScale (lam * lam) v := by
      rw [matVec_mul, heig, matVec_smul, heig]
      funext j; dsimp only [vecScale]; rw [mul_assoc]
    rw [hAsq, hnegId_vec] at h1
    have hne : ∃ j : Fin 2, v j ≠ 0 := by
      by_contra hall
      apply hv; funext j; by_contra hj; exact hall ⟨j, hj⟩
    rcases hne with ⟨j, hj⟩
    have hjj := congrFun h1 j
    dsimp only [vecScale] at hjj
    exact mul_right_cancel₀ hj hjj.symm
  have hlam_pm : lam = i ∨ lam = -i := by
    have hfac : (lam - i) * (lam + i) = 0 := by
      rw [sub_mul, mul_add, mul_add, hlam_sq, hi, mul_comm i lam, sub_eq_add_neg, neg_add,
        add_assoc (-1) (lam * i), ← add_assoc (lam * i), add_neg_cancel, zero_add,
        add_comm (-1), neg_neg, add_neg_cancel]
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2'
  have hex_v0 : ∃ v0 : Vec K 2, v0 ≠ vecZero ∧ matVec A v0 = vecScale i v0 := by
    rcases hlam_pm with rfl | rfl
    · exact ⟨v, hv, heig⟩
    · refine ⟨matVec B v, hBv_ne v hv, ?_⟩
      have hsc : ∀ (c : K) (M : Mat K 2) (u : Vec K 2), matVec (matScale c M) u = vecScale c (matVec M u) :=
        fun c M u => by
          funext r; dsimp only [matVec, vecScale, matScale]; rw [finSum_two, finSum_two, mul_add, mul_assoc, mul_assoc]
      rw [← matVec_mul, hAB, hsc, matVec_mul, heig, matVec_smul]
      funext j; dsimp only [vecScale]; simp
  rcases hex_v0 with ⟨v0, hv0_ne, hAv0⟩
  let w0 : Vec K 2 := matVec B v0
  have hAw0 : matVec A w0 = vecScale (-i) w0 := by
    have hsc : ∀ (c : K) (M : Mat K 2) (u : Vec K 2), matVec (matScale c M) u = vecScale c (matVec M u) :=
      fun c M u => by
        funext r; dsimp only [matVec, vecScale, matScale]; rw [finSum_two, finSum_two, mul_add, mul_assoc, mul_assoc]
    dsimp only [w0]
    rw [← matVec_mul, hAB, hsc, matVec_mul, hAv0, matVec_smul]
    funext j; dsimp only [vecScale]; simp
  have hBw0 : matVec B w0 = vecScale (-1) v0 := by
    dsimp only [w0]; rw [← matVec_mul, hBsq, hnegId_vec]
  let P : Mat K 2 := mat2 (v0 ⟨0, by decide⟩) (-(w0 ⟨0, by decide⟩))
                          (v0 ⟨1, by decide⟩) (-(w0 ⟨1, by decide⟩))
  have hdetP_ne : det2 P ≠ 0 := by
    intro hdet0
    -- If det2 P = 0, then v0 and w0 are linearly dependent, contradicting distinct eigenvalues i ≠ -i
    have h2i_ne : (2 : K) * i ≠ 0 := by
      intro h; rcases mul_eq_zero.mp h with h2z | hiz
      · exact h2 h2z
      · rw [hiz, zero_mul] at hi; exact (zero_ne_one : (0 : K) ≠ 1) (neg_eq_zero.mp hi.symm).symm
    have hcross : v0 ⟨0, by decide⟩ * w0 ⟨1, by decide⟩ = v0 ⟨1, by decide⟩ * w0 ⟨0, by decide⟩ := by
      dsimp only [P] at hdet0; rw [det2_mat2] at hdet0
      rw [mul_neg, neg_mul, sub_neg_eq_add] at hdet0
      have := neg_inj.mp (eq_neg_of_add_eq_zero_left hdet0)
      rw [this, mul_comm]
    have hdep : ∃ c : K, w0 = vecScale c v0 := by
      by_cases h0 : v0 ⟨0, by decide⟩ ≠ 0
      · refine ⟨w0 ⟨0, by decide⟩ * (v0 ⟨0, by decide⟩)⁻¹, ?_⟩
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ => dsimp only [vecScale]; rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
        | 1, _ =>
          dsimp only [vecScale]
          apply mul_left_cancel₀ h0
          rw [hcross, mul_comm (w0 ⟨0, by decide⟩) (v0 ⟨0, by decide⟩)⁻¹,
            ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, mul_comm]
      · have h0z : v0 ⟨0, by decide⟩ = 0 := Classical.not_not.mp h0
        have h1 : v0 ⟨1, by decide⟩ ≠ 0 := by
          intro h1z; apply hv0_ne; funext ⟨j, hj⟩; match j, hj with
          | 0, _ => exact h0z | 1, _ => exact h1z
        have hw0z : w0 ⟨0, by decide⟩ = 0 := by
          rw [h0z, zero_mul] at hcross
          exact (mul_eq_zero.mp hcross.symm).resolve_left h1
        refine ⟨w0 ⟨1, by decide⟩ * (v0 ⟨1, by decide⟩)⁻¹, ?_⟩
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ => dsimp only [vecScale]; rw [h0z, mul_zero, hw0z]
        | 1, _ => dsimp only [vecScale]; rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
    rcases hdep with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro hcz; apply hBv_ne v0 hv0_ne
      change w0 = vecZero; rw [hc, hcz]; funext j; simp [vecScale, vecZero]
    have heq1 : vecScale (-i) (vecScale c v0) = vecScale c (vecScale i v0) := by
      rw [← hc, ← hAw0, hc, matVec_smul, hAv0]
    have hne : ∃ j : Fin 2, v0 j ≠ 0 := by
      by_contra hall; apply hv0_ne; funext j; by_contra hj; exact hall ⟨j, hj⟩
    rcases hne with ⟨j, hj⟩
    have hjj := congrFun heq1 j
    dsimp only [vecScale] at hjj
    have h2ic : (2 : K) * i * c * v0 j = 0 := by
      rw [two_mul, add_mul, add_mul]
      calc i * c * v0 j + i * c * v0 j = i * (c * v0 j) + c * (i * v0 j) := by
            rw [mul_assoc, mul_left_comm i c]
        _ = i * (c * v0 j) + (-i) * (c * v0 j) := by rw [← hjj]
        _ = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
    have h1 := (mul_eq_zero.mp h2ic).resolve_right hj
    exact hc_ne ((mul_eq_zero.mp h1).resolve_left h2i_ne)
  let Pinv : Mat K 2 := matScale (det2 P)⁻¹
    (mat2 (-(w0 ⟨1, by decide⟩)) (w0 ⟨0, by decide⟩) (-(v0 ⟨1, by decide⟩)) (v0 ⟨0, by decide⟩))
  have hPPinv : matMul P Pinv = matId 2 := by
    dsimp only [P, Pinv]
    rw [matMul_scale_right, mat2_mul]
    have hdet_eq : det2 P = -(v0 ⟨0, by decide⟩ * w0 ⟨1, by decide⟩) + w0 ⟨0, by decide⟩ * v0 ⟨1, by decide⟩ := by
      dsimp only [P]; rw [det2_mat2, mul_neg, neg_mul, sub_neg_eq_add, mul_comm (w0 ⟨0, by decide⟩)]
    funext ⟨r, hr⟩ ⟨c, hc⟩
    match r, hr, c, hc with
    | 0, _, 0, _ =>
      dsimp only [matScale, mat2, matId]; simp only [ite_true]
      have : v0 ⟨0, by decide⟩ * -w0 ⟨1, by decide⟩ + -w0 ⟨0, by decide⟩ * -v0 ⟨1, by decide⟩ = det2 P := by
        rw [hdet_eq, mul_neg, neg_mul, mul_neg, neg_neg]
      rw [this, inv_mul_cancel₀ hdetP_ne]
    | 0, _, 1, _ =>
      simp only [matScale, mat2, matId]
      rw [if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.zero_ne_one)]
      have : v0 ⟨0, by decide⟩ * w0 ⟨0, by decide⟩ + -w0 ⟨0, by decide⟩ * v0 ⟨0, by decide⟩ = 0 := by
        rw [neg_mul, mul_comm (w0 ⟨0, by decide⟩), add_neg_cancel]
      rw [this, mul_zero]
    | 1, _, 0, _ =>
      simp only [matScale, mat2, matId]
      rw [if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.one_ne_zero)]
      have : v0 ⟨1, by decide⟩ * -w0 ⟨1, by decide⟩ + -w0 ⟨1, by decide⟩ * -v0 ⟨1, by decide⟩ = 0 := by
        rw [mul_neg, neg_mul, mul_neg, neg_neg, mul_comm (w0 ⟨1, by decide⟩), neg_add_cancel]
      rw [this, mul_zero]
    | 1, _, 1, _ =>
      dsimp only [matScale, mat2, matId]; simp only [ite_true]
      have : v0 ⟨1, by decide⟩ * w0 ⟨0, by decide⟩ + -w0 ⟨1, by decide⟩ * v0 ⟨0, by decide⟩ = det2 P := by
        rw [hdet_eq, neg_mul, mul_comm (v0 ⟨1, by decide⟩), mul_comm (w0 ⟨1, by decide⟩), add_comm]
      rw [this, inv_mul_cancel₀ hdetP_ne]
  have hPinvP : matMul Pinv P = matId 2 := by
    dsimp only [P, Pinv]
    rw [matMul_scale_left, mat2_mul]
    have hdet_eq : det2 P = -(v0 ⟨0, by decide⟩ * w0 ⟨1, by decide⟩) + w0 ⟨0, by decide⟩ * v0 ⟨1, by decide⟩ := by
      dsimp only [P]; rw [det2_mat2, mul_neg, neg_mul, sub_neg_eq_add, mul_comm (w0 ⟨0, by decide⟩)]
    funext ⟨r, hr⟩ ⟨c, hc⟩
    match r, hr, c, hc with
    | 0, _, 0, _ =>
      dsimp only [matScale, mat2, matId]; simp only [ite_true]
      have : -w0 ⟨1, by decide⟩ * v0 ⟨0, by decide⟩ + w0 ⟨0, by decide⟩ * v0 ⟨1, by decide⟩ = det2 P := by
        rw [hdet_eq, neg_mul, mul_comm (w0 ⟨1, by decide⟩)]
      rw [this, inv_mul_cancel₀ hdetP_ne]
    | 0, _, 1, _ =>
      simp only [matScale, mat2, matId]
      rw [if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.zero_ne_one)]
      have : -w0 ⟨1, by decide⟩ * -w0 ⟨0, by decide⟩ + w0 ⟨0, by decide⟩ * -w0 ⟨1, by decide⟩ = 0 := by
        rw [neg_mul, mul_neg, neg_neg, mul_neg, mul_comm (w0 ⟨1, by decide⟩), add_neg_cancel]
      rw [this, mul_zero]
    | 1, _, 0, _ =>
      simp only [matScale, mat2, matId]
      rw [if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.one_ne_zero)]
      have : -v0 ⟨1, by decide⟩ * v0 ⟨0, by decide⟩ + v0 ⟨0, by decide⟩ * v0 ⟨1, by decide⟩ = 0 := by
        rw [neg_mul, mul_comm (v0 ⟨1, by decide⟩), neg_add_cancel]
      rw [this, mul_zero]
    | 1, _, 1, _ =>
      dsimp only [matScale, mat2, matId]; simp only [ite_true]
      have : -v0 ⟨1, by decide⟩ * -w0 ⟨0, by decide⟩ + v0 ⟨0, by decide⟩ * -w0 ⟨1, by decide⟩ = det2 P := by
        rw [hdet_eq, neg_mul, mul_neg, neg_neg, mul_neg, mul_comm (v0 ⟨1, by decide⟩), add_comm]
      rw [this, inv_mul_cancel₀ hdetP_ne]
  have hmatI : ρ.mat eI = mat2 i 0 0 (-i) := by
    dsimp only [ρ, sl23Rep2, eI]; rw [fromSL23_toSL23]
    change matMul (mat2 i 0 0 (-i)) (mat2 1 0 0 1) = mat2 i 0 0 (-i); rw [mat2_mul_one]
  have hmatJ : ρ.mat eJ = mat2 0 1 (-1) 0 := by
    dsimp only [ρ, sl23Rep2, eJ]; rw [fromSL23_toSL23]
    change matMul (mat2 0 1 (-1) 0) (mat2 1 0 0 1) = mat2 0 1 (-1) 0; rw [mat2_mul_one]
  have hmatT : ρ.mat eT = tMat i := by
    dsimp only [ρ, sl23Rep2, eT]; rw [fromSL23_toSL23]
    change matMul (mat2 1 0 0 1) (tMat i) = tMat i; rw [mat2_one_mul]
  -- Check A * P = P * matI and B * P = P * matJ
  have hAP : matMul A P = matMul P (ρ.mat eI) := by
    rw [hmatI]
    have hAr0 : ∀ r : Fin 2, A r ⟨0, by decide⟩ * v0 ⟨0, by decide⟩ + A r ⟨1, by decide⟩ * v0 ⟨1, by decide⟩ =
        i * v0 r := fun r => by
      have h := congrFun hAv0 r
      dsimp only [matVec, vecScale] at h; rw [finSum_two] at h; exact h
    have hAr1 : ∀ r : Fin 2, A r ⟨0, by decide⟩ * w0 ⟨0, by decide⟩ + A r ⟨1, by decide⟩ * w0 ⟨1, by decide⟩ =
        (-i) * w0 r := fun r => by
      have h := congrFun hAw0 r
      dsimp only [matVec, vecScale] at h; rw [finSum_two] at h; exact h
    funext ⟨r, hr⟩ ⟨c, hc⟩
    match r, hr, c, hc with
    | 0, _, 0, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]; rw [hAr0 ⟨0, by decide⟩]; simp [mul_comm]
    | 1, _, 0, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]; rw [hAr0 ⟨1, by decide⟩]; simp [mul_comm]
    | 0, _, 1, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]
      rw [mul_neg, mul_neg, ← neg_add, hAr1 ⟨0, by decide⟩]; simp [mul_comm]
    | 1, _, 1, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]
      rw [mul_neg, mul_neg, ← neg_add, hAr1 ⟨1, by decide⟩]; simp [mul_comm]
  have hBP : matMul B P = matMul P (ρ.mat eJ) := by
    rw [hmatJ]
    have hBr0 : ∀ r : Fin 2, B r ⟨0, by decide⟩ * v0 ⟨0, by decide⟩ + B r ⟨1, by decide⟩ * v0 ⟨1, by decide⟩ =
        w0 r := fun r => by
      have h : matVec B v0 r = w0 r := rfl
      dsimp only [matVec] at h; rw [finSum_two] at h; exact h
    have hBr1 : ∀ r : Fin 2, B r ⟨0, by decide⟩ * w0 ⟨0, by decide⟩ + B r ⟨1, by decide⟩ * w0 ⟨1, by decide⟩ =
        (-1) * v0 r := fun r => by
      have h := congrFun hBw0 r
      dsimp only [matVec, vecScale] at h; rw [finSum_two] at h; exact h
    funext ⟨r, hr⟩ ⟨c, hc⟩
    match r, hr, c, hc with
    | 0, _, 0, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]; rw [hBr0 ⟨0, by decide⟩]; simp
    | 1, _, 0, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]; rw [hBr0 ⟨1, by decide⟩]; simp
    | 0, _, 1, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]
      rw [mul_neg, mul_neg, ← neg_add, hBr1 ⟨0, by decide⟩]; simp
    | 1, _, 1, _ =>
      dsimp only [matMul]; rw [finSum_two, finSum_two]; simp only [P, mat2]
      rw [mul_neg, mul_neg, ← neg_add, hBr1 ⟨1, by decide⟩]; simp
  -- Now prove ρ(α(eT)) * P = P * ρ(eT)
  have hTP : matMul (ρ.mat (α.toFun eT)) P = matMul P (ρ.mat eT) := by
    let C := matMul Pinv (matMul (ρ.mat (α.toFun eT)) P)
    let D := matMul (tMat2 i) C
    have hPinvAP : matMul Pinv (matMul A P) = ρ.mat eI := by
      rw [hAP, ← matMul_assoc, hPinvP, matMul_id_left]
    have hPinvBP : matMul Pinv (matMul B P) = ρ.mat eJ := by
      rw [hBP, ← matMul_assoc, hPinvP, matMul_id_left]
    have hCI : matMul C (ρ.mat eI) = matMul (ρ.mat eJ) C := by
      have hrel : sl23Grp.mul eT eI = sl23Grp.mul eJ eT := by apply Subtype.ext; decide
      dsimp only [C]
      rw [matMul_assoc Pinv, matMul_assoc (ρ.mat (α.toFun eT)), ← hAP, ← matMul_assoc (ρ.mat (α.toFun eT)) A,
        ← ρ.map_mul, ← α.map_mul, hrel, α.map_mul, ρ.map_mul, matMul_assoc (ρ.mat (α.toFun eJ)),
        ← matMul_assoc Pinv (ρ.mat (α.toFun eJ))]
      have : matMul Pinv B = matMul (ρ.mat eJ) Pinv := by
        rw [← matMul_id_right (matMul Pinv B), ← hPPinv, ← matMul_assoc, matMul_assoc Pinv B P, hPinvBP]
      rw [this, matMul_assoc]
    have hCJ : matMul C (ρ.mat eJ) = matMul (ρ.mat eK) C := by
      have hrel : sl23Grp.mul eT eJ = sl23Grp.mul eK eT := by apply Subtype.ext; decide
      have hKeq : sl23Grp.mul eI eJ = eK := by apply Subtype.ext; decide
      have hKP : matMul (ρ.mat (α.toFun eK)) P = matMul P (ρ.mat eK) := by
        rw [← hKeq, α.map_mul, ρ.map_mul, ρ.map_mul, matMul_assoc, hBP, ← matMul_assoc, hAP, matMul_assoc]
      have hPinvKP : matMul Pinv (ρ.mat (α.toFun eK)) = matMul (ρ.mat eK) Pinv := by
        rw [← matMul_id_right (matMul Pinv (ρ.mat (α.toFun eK))), ← hPPinv, ← matMul_assoc,
          matMul_assoc Pinv, hKP, ← matMul_assoc, hPinvP, matMul_id_left]
      dsimp only [C]
      rw [matMul_assoc Pinv, matMul_assoc (ρ.mat (α.toFun eT)), ← hBP, ← matMul_assoc (ρ.mat (α.toFun eT)) B,
        ← ρ.map_mul, ← α.map_mul, hrel, α.map_mul, ρ.map_mul, matMul_assoc (ρ.mat (α.toFun eK)),
        ← matMul_assoc Pinv (ρ.mat (α.toFun eK)), hPinvKP, matMul_assoc]
    have hDI : matMul D (ρ.mat eI) = matMul (ρ.mat eI) D := by
      dsimp only [D]
      rw [matMul_assoc, hCI, ← matMul_assoc]
      have hconj : matMul (mat2 0 1 (-1) 0) (tMat i) = matMul (tMat i) (mat2 i 0 0 (-i)) := by
        have h := (tMat_conj_basis hi ⟨1, by decide⟩).symm
        simpa only [q8Act, q8BasisMat] using h
      have htJ : matMul (tMat2 i) (ρ.mat eJ) = matMul (ρ.mat eI) (tMat2 i) := by
        rw [hmatI, hmatJ]
        have h1 : matMul (tMat2 i) (matMul (mat2 0 1 (-1) 0) (tMat i)) =
            matMul (tMat2 i) (matMul (tMat i) (mat2 i 0 0 (-i))) := congrArg (matMul (tMat2 i)) hconj
        rw [← matMul_assoc (tMat2 i) (tMat i), tMat2_mul_tMat hi h2, mat2_one_mul] at h1
        have h2' := congrArg (fun M => matMul M (tMat2 i)) h1
        rw [matMul_assoc, matMul_assoc, tMat_mul_tMat2 hi h2, mat2_mul_one] at h2'
        exact h2'
      rw [htJ, matMul_assoc]
    have hDJ : matMul D (ρ.mat eJ) = matMul (ρ.mat eJ) D := by
      dsimp only [D]
      rw [matMul_assoc, hCJ, ← matMul_assoc]
      have hconj : matMul (mat2 0 i i 0) (tMat i) = matMul (tMat i) (mat2 0 1 (-1) 0) := by
        have h := (tMat_conj_basis hi ⟨2, by decide⟩).symm
        simpa only [q8Act, q8BasisMat] using h
      have hmatK : ρ.mat eK = mat2 0 i i 0 := by
        dsimp only [ρ, sl23Rep2, eK]; rw [fromSL23_toSL23]
        change matMul (mat2 0 i i 0) (mat2 1 0 0 1) = mat2 0 i i 0; rw [mat2_mul_one]
      have htK : matMul (tMat2 i) (ρ.mat eK) = matMul (ρ.mat eJ) (tMat2 i) := by
        rw [hmatJ, hmatK]
        have h1 : matMul (tMat2 i) (matMul (mat2 0 i i 0) (tMat i)) =
            matMul (tMat2 i) (matMul (tMat i) (mat2 0 1 (-1) 0)) := congrArg (matMul (tMat2 i)) hconj
        rw [← matMul_assoc (tMat2 i) (tMat i), tMat2_mul_tMat hi h2, mat2_one_mul] at h1
        have h2' := congrArg (fun M => matMul M (tMat2 i)) h1
        rw [matMul_assoc, matMul_assoc, tMat_mul_tMat2 hi h2, mat2_mul_one] at h2'
        exact h2'
      rw [htK, matMul_assoc]
    -- Since D commutes with matI = diag(i, -i) and matJ = [[0,1],[-1,0]], D = a * I
    let a := D ⟨0, by decide⟩ ⟨0, by decide⟩
    have hD_eq : D = matScale a (matId 2) := by
      have h2i_ne : (2 : K) * i ≠ 0 := by
        intro h; rcases mul_eq_zero.mp h with h2z | hiz
        · exact h2 h2z
        · rw [hiz, zero_mul] at hi; exact (zero_ne_one : (0 : K) ≠ 1) (neg_eq_zero.mp hi.symm).symm
      rw [hmatI] at hDI; rw [hmatJ] at hDJ
      have hD01 : D ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
        have h := congrFun (congrFun hDI ⟨0, by decide⟩) ⟨1, by decide⟩
        dsimp only [matMul] at h; rw [finSum_two, finSum_two] at h
        simp only [mat2, mul_zero, zero_mul, zero_add, add_zero, mul_neg] at h
        have hsum : (2 : K) * i * D ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
          rw [two_mul, add_mul, mul_comm i (D ⟨0, by decide⟩ ⟨1, by decide⟩)]
          calc D ⟨0, by decide⟩ ⟨1, by decide⟩ * i + D ⟨0, by decide⟩ ⟨1, by decide⟩ * i
              = D ⟨0, by decide⟩ ⟨1, by decide⟩ * i + (-(D ⟨0, by decide⟩ ⟨1, by decide⟩ * i)) := by
                rw [h, mul_comm]
            _ = 0 := add_neg_cancel _
        exact (mul_eq_zero.mp hsum).resolve_left h2i_ne
      have hD10 : D ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
        have h := congrFun (congrFun hDI ⟨1, by decide⟩) ⟨0, by decide⟩
        dsimp only [matMul] at h; rw [finSum_two, finSum_two] at h
        simp only [mat2, mul_zero, zero_mul, zero_add, add_zero, neg_mul] at h
        have hsum : (2 : K) * i * D ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
          rw [two_mul, add_mul, mul_comm i (D ⟨1, by decide⟩ ⟨0, by decide⟩)]
          calc D ⟨1, by decide⟩ ⟨0, by decide⟩ * i + D ⟨1, by decide⟩ ⟨0, by decide⟩ * i
              = (-(i * D ⟨1, by decide⟩ ⟨0, by decide⟩)) + D ⟨1, by decide⟩ ⟨0, by decide⟩ * i := by
                rw [← h]
            _ = 0 := by rw [mul_comm i, neg_add_cancel]
        exact (mul_eq_zero.mp hsum).resolve_left h2i_ne
      have hD11 : D ⟨1, by decide⟩ ⟨1, by decide⟩ = a := by
        have h := congrFun (congrFun hDJ ⟨0, by decide⟩) ⟨1, by decide⟩
        dsimp only [matMul] at h; rw [finSum_two, finSum_two] at h
        simp only [mat2, mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul] at h
        exact h.symm
      funext ⟨r, hr⟩ ⟨c, hc⟩
      match r, hr, c, hc with
      | 0, _, 0, _ => dsimp only [matScale, matId, a]; rw [if_pos rfl, mul_one]
      | 0, _, 1, _ =>
        dsimp only [matScale, matId]
        rw [if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.zero_ne_one), mul_zero, hD01]
      | 1, _, 0, _ =>
        dsimp only [matScale, matId]
        rw [if_neg (by intro h; exact absurd (congrArg Fin.val h) Nat.one_ne_zero), mul_zero, hD10]
      | 1, _, 1, _ => dsimp only [matScale, matId]; rw [if_pos rfl, mul_one, hD11]
    have hC_eq : C = matScale a (tMat i) := by
      have h1 : matMul (tMat i) D = C := by
        dsimp only [D]; rw [← matMul_assoc, tMat_mul_tMat2 hi h2, mat2_one_mul]
      rw [← h1, hD_eq, matMul_scale_right, matMul_id_right]
    have ha2 : a * a = 1 := by
      have hdetC : det2 C = 1 := by
        dsimp only [C]
        rw [det2_mul, det2_mul, det2_sl23Rep2 hi h2, one_mul, mul_comm (det2 Pinv), ← det2_mul, hPPinv]
        dsimp only [det2, matId]; simp
      rw [hC_eq, det2_scale] at hdetC
      have hdetT : det2 (tMat i) = 1 := by
        rw [← hmatT]; exact det2_sl23Rep2 hi h2 eT
      rw [hdetT, mul_one] at hdetC
      exact hdetC
    have ha3 : a * a * a = 1 := by
      have hC3 : matMul C (matMul C C) = matId 2 := by
        dsimp only [C]
        simp only [matMul_assoc]
        rw [← matMul_assoc P Pinv, hPPinv, matMul_id_left,
            ← matMul_assoc P Pinv, hPPinv, matMul_id_left,
            ← matMul_assoc (ρ.mat (α.toFun eT)) (ρ.mat (α.toFun eT)),
            ← matMul_assoc (matMul (ρ.mat (α.toFun eT)) (ρ.mat (α.toFun eT))) (ρ.mat (α.toFun eT)),
            ← ρ.map_mul, ← ρ.map_mul, ← α.map_mul, ← α.map_mul]
        have heT3 : sl23Grp.mul (sl23Grp.mul eT eT) eT = sl23Grp.one := by apply Subtype.ext; decide
        rw [heT3, α.map_one, ρ.map_one, matMul_id_left, hPinvP]
      rw [hC_eq, matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right,
          matMul_scale_right, matScale_comp, matScale_comp, tMat_mul_tMat hi h2, tMat_mul_tMat2 hi h2] at hC3
      have h00 := congrFun (congrFun hC3 ⟨0, by decide⟩) ⟨0, by decide⟩
      dsimp only [matScale, mat2, matId] at h00
      simpa [mul_assoc] using h00
    have ha1 : a = 1 := by
      calc a = a * 1 := (mul_one a).symm
        _ = a * (a * a) := by rw [ha2]
        _ = a * a * a := (mul_assoc a a a).symm
        _ = 1 := ha3
    have hC_t : C = ρ.mat eT := by
      rw [hC_eq, ha1, matScale_one, hmatT]
    calc matMul (ρ.mat (α.toFun eT)) P
        = matMul (matId 2) (matMul (ρ.mat (α.toFun eT)) P) := (matMul_id_left _).symm
      _ = matMul P C := by rw [← hPPinv, matMul_assoc]
      _ = matMul P (ρ.mat eT) := by rw [hC_t]
  -- Extend from {eI, eJ, eT} to all g ∈ SL(2,3)
  refine ⟨P, Pinv, hPPinv, hPinvP, fun g => ?_⟩
  have hmul_step : ∀ x y : SL23Elem,
      matMul (ρ.mat (α.toFun x)) P = matMul P (ρ.mat x) →
      matMul (ρ.mat (α.toFun y)) P = matMul P (ρ.mat y) →
      matMul (ρ.mat (α.toFun (sl23Grp.mul x y))) P = matMul P (ρ.mat (sl23Grp.mul x y)) := by
    intro x y hx hy
    rw [α.map_mul, ρ.map_mul, ρ.map_mul, matMul_assoc, hy, ← matMul_assoc, hx, matMul_assoc]
  have hKP : matMul (ρ.mat (α.toFun eK)) P = matMul P (ρ.mat eK) := by
    have h : sl23Grp.mul eI eJ = eK := by apply Subtype.ext; decide
    rw [← h]; exact hmul_step eI eJ hAP hBP
  have hNIP : matMul (ρ.mat (α.toFun eNI)) P = matMul P (ρ.mat eNI) := by
    have h : sl23Grp.mul eI eI = eNI := by apply Subtype.ext; decide
    rw [← h]; exact hmul_step eI eI hAP hAP
  have hT2P : matMul (ρ.mat (α.toFun (toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨2, by decide⟩)))) P =
      matMul P (ρ.mat (toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨2, by decide⟩))) := by
    have h : sl23Grp.mul eT eT = toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨2, by decide⟩) := by
      apply Subtype.ext; decide
    rw [← h]; exact hmul_step eT eT hTP hTP
  rw [← toSL23_fromSL23 g]
  rcases fromSL23 g with ⟨⟨⟨sv, hsv⟩, ⟨bv, hbv⟩⟩, ⟨rv, hrv⟩⟩
  have hq : matMul (ρ.mat (α.toFun (toSL23 ((⟨sv, hsv⟩, ⟨bv, hbv⟩), ⟨0, by decide⟩)))) P =
      matMul P (ρ.mat (toSL23 ((⟨sv, hsv⟩, ⟨bv, hbv⟩), ⟨0, by decide⟩))) := by
    match sv, hsv, bv, hbv with
    | 0, _, 0, _ => rw [toSL23_one, α.map_one, ρ.map_one, matMul_id_left, matMul_id_right]
    | 0, _, 1, _ => exact hAP
    | 0, _, 2, _ => exact hBP
    | 0, _, 3, _ => exact hKP
    | 1, _, 0, _ => exact hNIP
    | 1, _, 1, _ =>
      have h : sl23Grp.mul eNI eI = toSL23 ((⟨1, by decide⟩, ⟨1, by decide⟩), ⟨0, by decide⟩) := by
        apply Subtype.ext; decide
      rw [← h]; exact hmul_step eNI eI hNIP hAP
    | 1, _, 2, _ =>
      have h : sl23Grp.mul eNI eJ = toSL23 ((⟨1, by decide⟩, ⟨2, by decide⟩), ⟨0, by decide⟩) := by
        apply Subtype.ext; decide
      rw [← h]; exact hmul_step eNI eJ hNIP hBP
    | 1, _, 3, _ =>
      have h : sl23Grp.mul eNI eK = toSL23 ((⟨1, by decide⟩, ⟨3, by decide⟩), ⟨0, by decide⟩) := by
        apply Subtype.ext; decide
      rw [← h]; exact hmul_step eNI eK hNIP hKP
  have hr : matMul (ρ.mat (α.toFun (toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨rv, hrv⟩)))) P =
      matMul P (ρ.mat (toSL23 ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨rv, hrv⟩))) := by
    match rv, hrv with
    | 0, _ => rw [toSL23_one, α.map_one, ρ.map_one, matMul_id_left, matMul_id_right]
    | 1, _ => exact hTP
    | 2, _ => exact hT2P
  have hprod := hmul_step _ _ hq hr
  rw [toSL23_mul] at hprod
  have hsimp : ∀ (s : Fin 2) (b : Fin 4) (r : Fin 3),
      q8C3Mul ((s, b), ⟨0, by decide⟩) ((⟨0, by decide⟩, ⟨0, by decide⟩), r) = ((s, b), r) := by
    decide
  rwa [hsimp] at hprod

-- Cube root and square root existence in alg-closed field K
private theorem exists_kth_root {K : Type} [Field K] (hK : IsAlgClosedChar0 K)
    (c : K) (k : Nat) (hk : k = 2 ∨ k = 3) :
    ∃ μ : K, (if k = 2 then μ * μ else μ * μ * μ) = c := by
  rcases hk with rfl | rfl
  · simp only [ite_true]
    let A : Mat K 2 := mat2 0 c 1 0
    rcases hK.has_eigenvalue (by decide : 0 < 2) A with ⟨lam, v, hv, heig⟩
    have h0 : matVec A v ⟨0, by decide⟩ = lam * v ⟨0, by decide⟩ := congrFun heig ⟨0, by decide⟩
    have h1 : matVec A v ⟨1, by decide⟩ = lam * v ⟨1, by decide⟩ := congrFun heig ⟨1, by decide⟩
    have hm0 : matVec A v ⟨0, by decide⟩ = c * v ⟨1, by decide⟩ := by
      dsimp only [matVec]; rw [finSum_two]; simp [A, mat2]
    have hm1 : matVec A v ⟨1, by decide⟩ = v ⟨0, by decide⟩ := by
      dsimp only [matVec]; rw [finSum_two]; simp [A, mat2]
    rw [hm0] at h0; rw [hm1] at h1
    by_cases hv1 : v ⟨1, by decide⟩ = 0
    · exfalso; apply hv; funext ⟨j, hj⟩; match j, hj with
      | 0, _ => rw [h1, hv1, mul_zero]; rfl
      | 1, _ => exact hv1
    · refine ⟨lam, mul_right_cancel₀ hv1 ?_⟩
      calc lam * lam * v ⟨1, by decide⟩ = lam * (lam * v ⟨1, by decide⟩) := mul_assoc _ _ _
        _ = lam * v ⟨0, by decide⟩ := by rw [h1]
        _ = c * v ⟨1, by decide⟩ := h0.symm
  · simp only [show (3 : Nat) ≠ 2 by decide, ite_false]
    let A : Mat K 3 := fun r j =>
      if r.1 = 0 ∧ j.1 = 2 then c
      else if r.1 = 1 ∧ j.1 = 0 then 1
      else if r.1 = 2 ∧ j.1 = 1 then 1
      else 0
    have hsum3 : ∀ f : Fin 3 → K, finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
      intro f
      have hr : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
      dsimp only [finSum]; rw [hr]; simp only [List.foldl, zero_add]
    rcases hK.has_eigenvalue (by decide : 0 < 3) A with ⟨lam, v, hv, heig⟩
    have h0 : matVec A v ⟨0, by decide⟩ = lam * v ⟨0, by decide⟩ := congrFun heig ⟨0, by decide⟩
    have h1 : matVec A v ⟨1, by decide⟩ = lam * v ⟨1, by decide⟩ := congrFun heig ⟨1, by decide⟩
    have h2' : matVec A v ⟨2, by decide⟩ = lam * v ⟨2, by decide⟩ := congrFun heig ⟨2, by decide⟩
    have hm0 : matVec A v ⟨0, by decide⟩ = c * v ⟨2, by decide⟩ := by
      dsimp only [matVec]; rw [hsum3]; dsimp only [A]; simp
    have hm1 : matVec A v ⟨1, by decide⟩ = v ⟨0, by decide⟩ := by
      dsimp only [matVec]; rw [hsum3]; dsimp only [A]; simp
    have hm2 : matVec A v ⟨2, by decide⟩ = v ⟨1, by decide⟩ := by
      dsimp only [matVec]; rw [hsum3]; dsimp only [A]; simp
    rw [hm0] at h0; rw [hm1] at h1; rw [hm2] at h2'
    by_cases hv2 : v ⟨2, by decide⟩ = 0
    · exfalso; apply hv; funext ⟨j, hj⟩; match j, hj with
      | 0, _ => rw [h1, h2', hv2, mul_zero, mul_zero]; rfl
      | 1, _ => rw [h2', hv2, mul_zero]; rfl
      | 2, _ => exact hv2
    · refine ⟨lam, mul_right_cancel₀ hv2 ?_⟩
      calc lam * lam * lam * v ⟨2, by decide⟩
          = lam * (lam * (lam * v ⟨2, by decide⟩)) := by rw [mul_assoc, mul_assoc]
        _ = lam * (lam * v ⟨1, by decide⟩) := by rw [h2']
        _ = lam * v ⟨0, by decide⟩ := by rw [h1]
        _ = c * v ⟨2, by decide⟩ := h0.symm

-- Build coset transversal for any subgroup image of an embedding f : H ↪ G
private theorem exists_coset_transversal {H G : Type} {h g : Nat}
    (grpH : FinGrp H h) (grpG : FinGrp G g) (f : GrpHom grpH grpG) (hf : IsGrpEmbed f)
    (hh : 0 < h) :
    let S : Subgroup grpG :=
      { mem := fun x => ∃ a : H, f.toFun a = x
        one_mem := ⟨grpH.one, f.map_one⟩
        mul_mem := fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨grpH.mul a b, by rw [f.map_mul, ha, hb]⟩
        inv_mem := fun _ ⟨a, ha⟩ => ⟨grpH.inv a, by rw [grpHom_inv f, ha]⟩ }
    ∃ (k : Nat), g = k * h ∧ Nonempty (Transversal S k) := by
  classical
  intro S
  -- Auxiliary: given a list L of coset reps with pairwise distinct cosets, extend to full transversal
  have hext : ∀ (rem : Nat) (L : List G),
      L.length * h ≤ g →
      g - L.length * h ≤ rem →
      (∀ (i j : Fin L.length), i ≠ j → ¬ S.mem (grpG.mul (grpG.inv (L.get i)) (L.get j))) →
      ∃ (k : Nat), g = k * h ∧ Nonempty (Transversal S k) := by
    intro rem
    induction rem with
    | zero =>
      intro L hle hrem hdist
      have hge : L.length * h = g := by omega
      -- Map Fin L.length × Fin h → Fin g is injective, hence surjective by fin_inj_surj!
      let φ : Fin (L.length * h) → Fin g := fun p =>
        grpG.toFin (grpG.mul (L.get ⟨p.1 / h, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm L.length h))⟩)
          (f.toFun (grpH.ofFin ⟨p.1 % h, Nat.mod_lt _ hh⟩)))
      have hφ_inj : Function.Injective φ := by
        intro p₁ p₂ hp
        have heq := congrArg grpG.ofFin hp
        dsimp only [φ] at heq
        rw [grpG.ofFin_toFin, grpG.ofFin_toFin] at heq
        let i₁ : Fin L.length := ⟨p₁.1 / h, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p₁.2 (Nat.mul_comm L.length h))⟩
        let i₂ : Fin L.length := ⟨p₂.1 / h, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p₂.2 (Nat.mul_comm L.length h))⟩
        have hi : i₁ = i₂ := by
          by_contra hne
          apply hdist i₁ i₂ hne
          refine ⟨grpH.mul (grpH.ofFin ⟨p₁.1 % h, Nat.mod_lt _ hh⟩)
            (grpH.inv (grpH.ofFin ⟨p₂.1 % h, Nat.mod_lt _ hh⟩)), ?_⟩
          rw [f.map_mul, grpHom_inv f]
          have h1 : grpG.mul (grpG.inv (L.get i₁)) (grpG.mul (L.get i₁) (f.toFun (grpH.ofFin ⟨p₁.1 % h, Nat.mod_lt _ hh⟩))) =
              grpG.mul (grpG.inv (L.get i₁)) (grpG.mul (L.get i₂) (f.toFun (grpH.ofFin ⟨p₂.1 % h, Nat.mod_lt _ hh⟩))) :=
            congrArg (grpG.mul (grpG.inv (L.get i₁))) heq
          rw [← grpG.mul_assoc, grpG.mul_left_inv, grpG.one_mul, ← grpG.mul_assoc] at h1
          have h2 := congrArg (fun z => grpG.mul z (grpG.inv (f.toFun (grpH.ofFin ⟨p₂.1 % h, Nat.mod_lt _ hh⟩)))) h1
          rw [grpG.mul_assoc, grpG.mul_right_inv, grpG.mul_one] at h2
          exact h2
        have hq : p₁.1 / h = p₂.1 / h := congrArg Fin.val hi
        change grpG.mul (L.get i₁) _ = grpG.mul (L.get i₂) _ at heq
        rw [hi] at heq
        have hfb := grp_mul_left_cancel grpG heq
        have hb := hf hfb
        have hrm := congrArg (fun a => (grpH.toFin a).1) hb
        rw [grpH.toFin_ofFin, grpH.toFin_ofFin] at hrm
        dsimp only at hrm
        apply Fin.ext
        have hm1 := Nat.mod_add_div p₁.1 h
        have hm2 := Nat.mod_add_div p₂.1 h
        rw [hq] at hm1
        omega
      let φ' : Fin g → Fin g := fun p => φ ⟨p.1, by omega⟩
      have hφ'_inj : Function.Injective φ' := fun a b hab =>
        Fin.ext (Fin.mk.inj (hφ_inj hab))
      have hφ'_surj := fin_inj_surj φ' hφ'_inj
      have hcov : ∀ x : G, ∃ (i : Fin L.length) (s : G), S.mem s ∧ x = grpG.mul (L.get i) s := by
        intro x
        rcases hφ'_surj (grpG.toFin x) with ⟨p, hp⟩
        have hx := congrArg grpG.ofFin hp
        dsimp only [φ', φ] at hx
        rw [grpG.ofFin_toFin, grpG.ofFin_toFin] at hx
        exact ⟨⟨p.1 / h, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_eq p.2 hge.symm)⟩,
          f.toFun (grpH.ofFin ⟨p.1 % h, Nat.mod_lt _ hh⟩), ⟨_, rfl⟩, hx.symm⟩
      let idxFn : G → Fin L.length := fun x => Classical.choose (hcov x)
      let subFn : G → G := fun x => grpG.mul (grpG.inv (L.get (idxFn x))) x
      refine ⟨L.length, hge.symm, ⟨{
        rep := fun i => L.get i
        idx := idxFn
        sub := subFn
        sub_mem := fun x => by
          have hspec : ∃ s, S.mem s ∧ x = grpG.mul (L.get (idxFn x)) s := Classical.choose_spec (hcov x)
          rcases hspec with ⟨s, hs, hx⟩
          have h1 := congrArg (grpG.mul (grpG.inv (L.get (idxFn x)))) hx
          rw [← grpG.mul_assoc, grpG.mul_left_inv, grpG.one_mul] at h1
          dsimp only [subFn]; rw [h1]; exact hs
        decomp := fun x => by
          dsimp only [subFn]; rw [← grpG.mul_assoc, grpG.mul_right_inv, grpG.one_mul]
        unique := fun i s hs => by
          have hmem : S.mem (grpG.mul (grpG.inv (L.get (idxFn (grpG.mul (L.get i) s)))) (L.get i)) := by
            have hspec : ∃ s', S.mem s' ∧ grpG.mul (L.get i) s = grpG.mul (L.get (idxFn (grpG.mul (L.get i) s))) s' :=
              Classical.choose_spec (hcov (grpG.mul (L.get i) s))
            rcases hspec with ⟨s', hs', hde⟩
            have h1 := congrArg (grpG.mul (grpG.inv (L.get (idxFn (grpG.mul (L.get i) s))))) hde
            rw [← grpG.mul_assoc (grpG.inv (L.get (idxFn (grpG.mul (L.get i) s)))) (L.get (idxFn (grpG.mul (L.get i) s))),
                grpG.mul_left_inv, grpG.one_mul] at h1
            have h2 := congrArg (fun z => grpG.mul z (grpG.inv s)) h1
            rw [grpG.mul_assoc, grpG.mul_assoc, grpG.mul_right_inv, grpG.mul_one] at h2
            rw [h2]; exact S.mul_mem _ _ hs' (S.inv_mem _ hs)
          have hi : idxFn (grpG.mul (L.get i) s) = i := by
            by_contra hne; exact hdist _ _ hne hmem
          refine ⟨hi, ?_⟩
          dsimp only [subFn]; rw [hi, ← grpG.mul_assoc, grpG.mul_left_inv, grpG.one_mul] }⟩⟩
    | succ rem ih =>
      intro L hle hrem hdist
      by_cases hall : ∀ x : G, ∃ (i : Fin L.length), S.mem (grpG.mul (grpG.inv (L.get i)) x)
      · -- Already covers all of G!
        let idxFn : G → Fin L.length := fun x => Classical.choose (hall x)
        let subFn : G → G := fun x => grpG.mul (grpG.inv (L.get (idxFn x))) x
        -- Show g ≤ L.length * h via injection Fin g → Fin (L.length * h)
        let ψ : Fin g → Fin (L.length * h) := fun j =>
          let x := grpG.ofFin j
          let i := idxFn x
          let a := Classical.choose (Classical.choose_spec (hall x))
          ⟨i.1 * h + (grpH.toFin a).1, by
            have hi := i.2; have ha := (grpH.toFin a).2
            calc i.1 * h + (grpH.toFin a).1 < i.1 * h + h := Nat.add_lt_add_left ha _
              _ = (i.1 + 1) * h := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ L.length * h := Nat.mul_le_mul_right h hi⟩
        have hψ_inj : Function.Injective ψ := by
          intro j₁ j₂ hj
          have hval := congrArg Fin.val hj
          dsimp only [ψ] at hval
          have ha1 := (grpH.toFin (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₁))))).2
          have ha2 := (grpH.toFin (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₂))))).2
          have hi_eq : (idxFn (grpG.ofFin j₁)).1 = (idxFn (grpG.ofFin j₂)).1 := by
            have hd1 : ((idxFn (grpG.ofFin j₁)).1 * h +
                (grpH.toFin (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₁))))).1) / h =
                (idxFn (grpG.ofFin j₁)).1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt ha1, Nat.add_zero]
            have hd2 : ((idxFn (grpG.ofFin j₂)).1 * h +
                (grpH.toFin (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₂))))).1) / h =
                (idxFn (grpG.ofFin j₂)).1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt ha2, Nat.add_zero]
            rw [← hd1, ← hd2, hval]
          have ha_eq : grpH.toFin (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₁)))) =
              grpH.toFin (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₂)))) := by
            apply Fin.ext; rw [hi_eq] at hval; omega
          have ha_eq' : Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₁))) =
              Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₂))) := by
            have := congrArg grpH.ofFin ha_eq; rwa [grpH.ofFin_toFin, grpH.ofFin_toFin] at this
          have hs1 : f.toFun (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₁)))) =
              grpG.mul (grpG.inv (L.get (idxFn (grpG.ofFin j₁)))) (grpG.ofFin j₁) :=
            Classical.choose_spec (Classical.choose_spec (hall (grpG.ofFin j₁)))
          have hs2 : f.toFun (Classical.choose (Classical.choose_spec (hall (grpG.ofFin j₂)))) =
              grpG.mul (grpG.inv (L.get (idxFn (grpG.ofFin j₂)))) (grpG.ofFin j₂) :=
            Classical.choose_spec (Classical.choose_spec (hall (grpG.ofFin j₂)))
          rw [ha_eq', Fin.ext hi_eq] at hs1
          have hx := grp_mul_left_cancel grpG (hs1.symm.trans hs2)
          have := congrArg grpG.toFin hx
          rwa [grpG.toFin_ofFin, grpG.toFin_ofFin] at this
        have hge : g ≤ L.length * h := by
          by_contra hlt
          have hlt' : L.length * h + 1 ≤ g := by omega
          let ψ' : Fin (L.length * h + 1) → Fin (L.length * h) := fun j => ψ ⟨j.1, by omega⟩
          rcases pigeonhole_fin ψ' with ⟨a, b, hab, heq⟩
          exact Nat.ne_of_lt hab (Fin.mk.inj (hψ_inj heq))
        have heq_ord : g = L.length * h := by omega
        refine ⟨L.length, heq_ord, ⟨{
          rep := fun i => L.get i
          idx := idxFn
          sub := subFn
          sub_mem := fun x => Classical.choose_spec (hall x)
          decomp := fun x => by
            dsimp only [subFn]; rw [← grpG.mul_assoc, grpG.mul_right_inv, grpG.one_mul]
          unique := fun i s hs => by
            have hmem : S.mem (grpG.mul (grpG.inv (L.get (idxFn (grpG.mul (L.get i) s)))) (L.get i)) := by
              have h1 := Classical.choose_spec (hall (grpG.mul (L.get i) s))
              have h2 := S.mul_mem _ _ h1 (S.inv_mem _ hs)
              rwa [grpG.mul_assoc, grpG.mul_assoc, grpG.mul_right_inv, grpG.mul_one] at h2
            have hi : idxFn (grpG.mul (L.get i) s) = i := by
              by_contra hne; exact hdist _ _ hne hmem
            refine ⟨hi, ?_⟩
            dsimp only [subFn]; rw [hi, ← grpG.mul_assoc, grpG.mul_left_inv, grpG.one_mul] }⟩⟩
      · -- Extend L by an uncovered element y
        have hex : ∃ y : G, ∀ i : Fin L.length, ¬ S.mem (grpG.mul (grpG.inv (L.get i)) y) := by
          by_contra hno
          apply hall; intro x; by_contra hx; exact hno ⟨x, fun i hi => hx ⟨i, hi⟩⟩
        rcases hex with ⟨y, hy⟩
        let L' := y :: L
        have hdist' : ∀ (i j : Fin L'.length), i ≠ j →
            ¬ S.mem (grpG.mul (grpG.inv (L'.get i)) (L'.get j)) := by
          rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hne hmem
          cases iv with
          | zero =>
            cases jv with
            | zero => exact hne rfl
            | succ j' =>
              have hinv := S.inv_mem _ hmem
              rw [grp_inv_mul grpG, grp_inv_inv grpG] at hinv
              exact hy ⟨j', by dsimp only [L'] at hjv; simp at hjv; omega⟩ hinv
          | succ i' =>
            cases jv with
            | zero =>
              exact hy ⟨i', by dsimp only [L'] at hiv; simp at hiv; omega⟩ hmem
            | succ j' =>
              have hne' : (⟨i', by dsimp only [L'] at hiv; simp at hiv; omega⟩ : Fin L.length) ≠
                  ⟨j', by dsimp only [L'] at hjv; simp at hjv; omega⟩ := by
                intro h; apply hne; apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val h)
              exact hdist _ _ hne' hmem
        -- Prove L'.length * h ≤ g via injection Fin (L'.length * h) → Fin g
        have hle' : L'.length * h ≤ g := by
          by_contra hgt
          have hgt' : g + 1 ≤ L'.length * h := by omega
          let φ : Fin (g + 1) → Fin g := fun p =>
            grpG.toFin (grpG.mul (L'.get ⟨p.1 / h, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le p.2 hgt')⟩)
              (f.toFun (grpH.ofFin ⟨p.1 % h, Nat.mod_lt _ hh⟩)))
          rcases pigeonhole_fin φ with ⟨p₁, p₂, hne, hp⟩
          have heq := congrArg grpG.ofFin hp
          dsimp only [φ] at heq
          rw [grpG.ofFin_toFin, grpG.ofFin_toFin] at heq
          let i₁ : Fin L'.length := ⟨p₁.1 / h, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le p₁.2 hgt')⟩
          let i₂ : Fin L'.length := ⟨p₂.1 / h, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le p₂.2 hgt')⟩
          have hi : i₁ = i₂ := by
            by_contra hne_i
            apply hdist' i₁ i₂ hne_i
            refine ⟨grpH.mul (grpH.ofFin ⟨p₁.1 % h, Nat.mod_lt _ hh⟩)
              (grpH.inv (grpH.ofFin ⟨p₂.1 % h, Nat.mod_lt _ hh⟩)), ?_⟩
            rw [f.map_mul, grpHom_inv f]
            have h1 := congrArg (grpG.mul (grpG.inv (L'.get i₁))) heq
            rw [← grpG.mul_assoc, grpG.mul_left_inv, grpG.one_mul, ← grpG.mul_assoc] at h1
            have h2 := congrArg (fun z => grpG.mul z (grpG.inv (f.toFun (grpH.ofFin ⟨p₂.1 % h, Nat.mod_lt _ hh⟩)))) h1
            rw [grpG.mul_assoc, grpG.mul_right_inv, grpG.mul_one] at h2
            exact h2
          have hq : p₁.1 / h = p₂.1 / h := congrArg Fin.val hi
          change grpG.mul (L'.get i₁) _ = grpG.mul (L'.get i₂) _ at heq
          rw [hi] at heq
          have hb := hf (grp_mul_left_cancel grpG heq)
          have hrm := congrArg (fun a => (grpH.toFin a).1) hb
          rw [grpH.toFin_ofFin, grpH.toFin_ofFin] at hrm
          dsimp only at hrm
          have hm1 := Nat.mod_add_div p₁.1 h
          have hm2 := Nat.mod_add_div p₂.1 h
          rw [hq] at hm1
          exact Nat.ne_of_lt hne (by omega)
        have hrem' : g - L'.length * h ≤ rem := by
          have hlen : L'.length = L.length + 1 := rfl
          rw [hlen, Nat.add_mul, Nat.one_mul]
          omega
        exact ih L' hle' hrem' hdist'
  exact hext g [] (by simp) (by omega) (fun i => absurd i.2 (Nat.not_lt_zero _))

-- Matrix power helper
private def matPow2 {K : Type} [Field K] (A : Mat K 2) : Nat → Mat K 2
  | 0 => matId 2
  | n + 1 => matMul A (matPow2 A n)

private theorem matPow2_add {K : Type} [Field K] (A : Mat K 2) (a b : Nat) :
    matPow2 A (a + b) = matMul (matPow2 A a) (matPow2 A b) := by
  induction a with
  | zero => rw [Nat.zero_add]; dsimp only [matPow2]; rw [matMul_id_left]
  | succ a ih =>
    rw [Nat.succ_add]; dsimp only [matPow2]; rw [ih, matMul_assoc]

private theorem sl23_lower_bound {K M : Type} [Field K] (hK : IsAlgClosedChar0 K)
    {m : Nat} (grpM : FinGrp M m) (f : GrpHom sl23Grp grpM)
    (hM : IsMGroup K grpM) (hf : IsGrpEmbed f) :
    4 * 24 ≤ m := by
  classical
  let S : Subgroup grpM :=
    { mem := fun x => ∃ a : SL23Elem, f.toFun a = x
      one_mem := ⟨sl23Grp.one, f.map_one⟩
      mul_mem := fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨sl23Grp.mul a b, by rw [f.map_mul, ha, hb]⟩
      inv_mem := fun _ ⟨a, ha⟩ => ⟨sl23Grp.inv a, by rw [grpHom_inv f, ha]⟩ }
  rcases exists_coset_transversal sl23Grp grpM f hf (by decide : 0 < 24) with ⟨k, hord, ⟨T⟩⟩
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (grpM.toFin grpM.one).2
  have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, Nat.zero_mul] at hord; omega
  -- Rule out k = 1
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    rw [hk1, Nat.one_mul] at hord
    let φ : Fin 24 → Fin 24 := fun i => ⟨(grpM.toFin (f.toFun (sl23Grp.ofFin i))).1, by omega⟩
    have hφ_inj : Function.Injective φ := fun a b hab => by
      have h1 : grpM.toFin (f.toFun (sl23Grp.ofFin a)) = grpM.toFin (f.toFun (sl23Grp.ofFin b)) :=
        Fin.ext (Fin.mk.inj hab)
      have h2 := congrArg grpM.ofFin h1
      rw [grpM.ofFin_toFin, grpM.ofFin_toFin] at h2
      have h3 := congrArg sl23Grp.toFin (hf h2)
      rwa [sl23Grp.toFin_ofFin, sl23Grp.toFin_ofFin] at h3
    have hφ_surj := fin_inj_surj φ hφ_inj
    have hf_surj : IsGrpSurj f := fun y => by
      rcases hφ_surj ⟨(grpM.toFin y).1, by omega⟩ with ⟨i, hi⟩
      refine ⟨sl23Grp.ofFin i, ?_⟩
      have h1 : grpM.toFin (f.toFun (sl23Grp.ofFin i)) = grpM.toFin y := Fin.ext (Fin.mk.inj hi)
      have h2 := congrArg grpM.ofFin h1
      rwa [grpM.ofFin_toFin, grpM.ofFin_toFin] at h2
    let fInv : GrpHom grpM sl23Grp :=
      { toFun := fun y => Classical.choose (hf_surj y)
        map_one := hf (by rw [Classical.choose_spec (hf_surj grpM.one), f.map_one])
        map_mul := fun x y => hf (by
          rw [Classical.choose_spec (hf_surj (grpM.mul x y)), f.map_mul,
              Classical.choose_spec (hf_surj x), Classical.choose_spec (hf_surj y)]) }
    have hfInv_surj : IsGrpSurj fInv := fun a =>
      ⟨f.toFun a, hf (Classical.choose_spec (hf_surj (f.toFun a)))⟩
    exact sl23_not_mgroup hK (part1_quotient grpM sl23Grp fInv hfInv_surj hM)
  -- Rule out k = 2 and k = 3 via unified cyclic-extension + sl23_aut_conj contradiction
  have hk_ge4 : 4 ≤ k := by
    by_contra hk_lt4
    have hk23 : k = 2 ∨ k = 3 := by omega
    -- Step A: Show S is normal in grpM
    have hS_norm : IsNormal S := by
      have hidx_eq : ∀ a b : M, T.idx a = T.idx b ↔ S.mem (grpM.mul (grpM.inv a) b) := by
        intro a b
        constructor
        · intro hab
          rw [T.decomp a, T.decomp b, hab, grp_inv_mul grpM, grpM.mul_assoc,
            ← grpM.mul_assoc (grpM.inv (T.rep (T.idx b))), grpM.mul_left_inv, grpM.one_mul]
          exact S.mul_mem _ _ (S.inv_mem _ (T.sub_mem a)) (T.sub_mem b)
        · intro hmem
          have h1 : b = grpM.mul (T.rep (T.idx a)) (grpM.mul (T.sub a) (grpM.mul (grpM.inv a) b)) := by
            rw [← grpM.mul_assoc, ← T.decomp a, ← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul]
          rw [h1]
          exact (T.unique (T.idx a) _ (S.mul_mem _ _ (T.sub_mem a) hmem)).1.symm
      have hmem_iff : ∀ a : M, S.mem a ↔ T.idx a = T.idx grpM.one := fun a => by
        have h := hidx_eq grpM.one a
        rw [grp_inv_one grpM, grpM.one_mul] at h
        exact ⟨fun ha => (h.mpr ha).symm, fun hi => h.mp hi.symm⟩
      rcases hk23 with hk2 | hk3
      · -- k = 2: any index-2 subgroup is normal
        subst hk2
        intro g s hs
        by_cases hg : S.mem g
        · exact S.mul_mem _ _ (S.mul_mem _ _ hg hs) (S.inv_mem _ hg)
        · by_contra hns
          have h01 : ∀ i : Fin 2, i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := fun ⟨v, hv⟩ => by
            cases v with | zero => left; rfl | succ v' => right; exact Fin.ext (by dsimp only; omega)
          have hne_g : T.idx g ≠ T.idx grpM.one := fun h => hg ((hmem_iff g).mpr h)
          have hne_c : T.idx (grpM.mul (grpM.mul g s) (grpM.inv g)) ≠ T.idx grpM.one :=
            fun h => hns ((hmem_iff _).mpr h)
          have hsame : T.idx g = T.idx (grpM.mul (grpM.mul g s) (grpM.inv g)) := by
            rcases h01 (T.idx grpM.one) with h1 | h1 <;>
            rcases h01 (T.idx g) with h2' | h2' <;>
            rcases h01 (T.idx (grpM.mul (grpM.mul g s) (grpM.inv g))) with h3 | h3 <;>
              first | exact h2'.trans h3.symm | exact absurd (h2'.trans h1.symm) hne_g |
                exact absurd (h3.trans h1.symm) hne_c
          have hsm := (hidx_eq _ _).mp hsame
          rw [← grpM.mul_assoc, ← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at hsm
          have hginv : S.mem (grpM.inv g) := by
            have := S.mul_mem _ _ (S.inv_mem _ hs) hsm
            rwa [← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at this
          have := S.inv_mem _ hginv
          rw [grp_inv_inv grpM] at this
          exact hg this
      · -- k = 3: use sl23_no_index2!
        subst hk3
        intro g s hs
        rcases hs with ⟨a, rfl⟩
        by_cases hg : S.mem g
        · exact S.mul_mem _ _ (S.mul_mem _ _ hg ⟨a, rfl⟩) (S.inv_mem _ hg)
        · -- Let x = grpM.inv g ∉ S; show ∀ b : SL23Elem, S.mem (x⁻¹ * f b * x) = S.mem (g * f b * g⁻¹)
          let x := grpM.inv g
          have hx : ¬ S.mem x := fun h => hg (by have := S.inv_mem _ h; rwa [grp_inv_inv grpM] at this)
          let i0 := T.idx grpM.one
          let ix := T.idx x
          have hix_ne : ix ≠ i0 := fun h => hx ((hmem_iff x).mpr h)
          let Hx : Subgroup sl23Grp :=
            { mem := fun b => S.mem (grpM.mul (grpM.inv x) (grpM.mul (f.toFun b) x))
              one_mem := by rw [f.map_one, grpM.one_mul, grpM.mul_left_inv]; exact S.one_mem
              mul_mem := fun b₁ b₂ h₁ h₂ => by
                rw [f.map_mul]
                have h := S.mul_mem _ _ h₁ h₂
                have heq : grpM.mul (grpM.mul (grpM.inv x) (grpM.mul (f.toFun b₁) x))
                    (grpM.mul (grpM.inv x) (grpM.mul (f.toFun b₂) x)) =
                    grpM.mul (grpM.inv x) (grpM.mul (grpM.mul (f.toFun b₁) (f.toFun b₂)) x) := by
                  simp only [grpM.mul_assoc]
                  rw [← grpM.mul_assoc x (grpM.inv x), grpM.mul_right_inv, grpM.one_mul]
                rwa [heq] at h
              inv_mem := fun b hb => by
                have h := S.inv_mem _ hb
                rw [grp_inv_mul grpM, grp_inv_mul grpM, grp_inv_inv grpM, ← grpHom_inv f, grpM.mul_assoc] at h
                dsimp only [x]; rw [grp_inv_inv grpM]; exact h }
          have hHx_iff : ∀ b : SL23Elem, Hx.mem b ↔ T.idx (grpM.mul (f.toFun b) x) = ix := fun b => by
            dsimp only [Hx, ix]
            rw [← hidx_eq x (grpM.mul (f.toFun b) x)]
            exact eq_comm
          have hne_i0 : ∀ b : SL23Elem, T.idx (grpM.mul (f.toFun b) x) ≠ i0 := by
            intro b h
            have hbx : S.mem (grpM.mul (f.toFun b) x) := (hmem_iff _).mpr h
            have := S.mul_mem _ _ (S.inv_mem _ ⟨b, rfl⟩) hbx
            rw [← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at this
            exact hx this
          have hall_Hx : ∀ b : SL23Elem, Hx.mem b := by
            by_contra hnot
            have hex : ∃ b0 : SL23Elem, ¬ Hx.mem b0 := by
              by_contra hno; apply hnot; intro b; by_contra hb; exact hno ⟨b, hb⟩
            rcases hex with ⟨b0, hb0⟩
            have hiy_ne0 : T.idx (grpM.mul (f.toFun b0) x) ≠ i0 := hne_i0 b0
            have hiy_nex : T.idx (grpM.mul (f.toFun b0) x) ≠ ix := fun h => hb0 ((hHx_iff b0).mpr h)
            have hfin3 : ∀ j : Fin 3, j = i0 ∨ j = ix ∨ j = T.idx (grpM.mul (f.toFun b0) x) := by
              intro j
              by_contra hnone
              have h1 : j ≠ i0 := fun h => hnone (Or.inl h)
              have h2' : j ≠ ix := fun h => hnone (Or.inr (Or.inl h))
              have h3 : j ≠ T.idx (grpM.mul (f.toFun b0) x) := fun h => hnone (Or.inr (Or.inr h))
              have := j.2; have := i0.2; have := ix.2; have := (T.idx (grpM.mul (f.toFun b0) x)).2
              have h1v : j.1 ≠ i0.1 := fun hv => h1 (Fin.ext hv)
              have h2v : j.1 ≠ ix.1 := fun hv => h2' (Fin.ext hv)
              have h3v : j.1 ≠ (T.idx (grpM.mul (f.toFun b0) x)).1 := fun hv => h3 (Fin.ext hv)
              have h4v : ix.1 ≠ i0.1 := fun hv => hix_ne (Fin.ext hv)
              have h5v : (T.idx (grpM.mul (f.toFun b0) x)).1 ≠ i0.1 := fun hv => hiy_ne0 (Fin.ext hv)
              have h6v : (T.idx (grpM.mul (f.toFun b0) x)).1 ≠ ix.1 := fun hv => hiy_nex (Fin.ext hv)
              omega
            -- Build Transversal Hx 2 with reps 1 and b0!
            let T2 : Transversal Hx 2 :=
              { rep := fun j => if j.1 = 0 then sl23Grp.one else b0
                idx := fun b => if Hx.mem b then ⟨0, by decide⟩ else ⟨1, by decide⟩
                sub := fun b => if Hx.mem b then b else sl23Grp.mul (sl23Grp.inv b0) b
                sub_mem := fun b => by
                  by_cases hb : Hx.mem b
                  · simp [hb]
                  · simp only [hb, ↓reduceIte]
                    have hb_eq : T.idx (grpM.mul (f.toFun b) x) = T.idx (grpM.mul (f.toFun b0) x) := by
                      rcases hfin3 (T.idx (grpM.mul (f.toFun b) x)) with h0 | h1 | h2'
                      · exact absurd h0 (hne_i0 b)
                      · exact absurd ((hHx_iff b).mpr h1) hb
                      · exact h2'
                    have hsm := (hidx_eq _ _).mp hb_eq.symm
                    rw [grp_inv_mul grpM, grpM.mul_assoc, ← grpM.mul_assoc (grpM.inv (f.toFun b0)),
                      ← grpHom_inv f, ← f.map_mul] at hsm
                    exact hsm
                decomp := fun b => by
                  by_cases hb : Hx.mem b
                  · simp only [hb, ↓reduceIte, sl23Grp.one_mul]
                  · simp only [hb, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, ← sl23Grp.mul_assoc,
                      sl23Grp.mul_right_inv, sl23Grp.one_mul]
                unique := fun j h hh => by
                  rcases j with ⟨jv, hjv⟩
                  match jv, hjv with
                  | 0, _ =>
                    simp [hh, sl23Grp.one_mul]
                  | 1, _ =>
                    have hnb : ¬ Hx.mem (sl23Grp.mul b0 h) := by
                      intro hmem
                      have := Hx.mul_mem _ _ hmem (Hx.inv_mem _ hh)
                      rw [sl23Grp.mul_assoc, sl23Grp.mul_right_inv, sl23Grp.mul_one] at this
                      exact hb0 this
                    simp [hnb, ← sl23Grp.mul_assoc, sl23Grp.mul_left_inv, sl23Grp.one_mul] }
            exact sl23_no_index2 Hx ⟨T2⟩
          have ha := hall_Hx a
          dsimp only [Hx, x] at ha
          rwa [grp_inv_inv grpM, ← grpM.mul_assoc] at ha
    -- Step B: Pick generator x ∈ M \ S with x^k ∈ S and unique decomposition M = ⋃_{r < k} x^r S
    have hidx_eq : ∀ a b : M, T.idx a = T.idx b ↔ S.mem (grpM.mul (grpM.inv a) b) := by
      intro a b
      constructor
      · intro hab
        rw [T.decomp a, T.decomp b, hab, grp_inv_mul grpM, grpM.mul_assoc,
          ← grpM.mul_assoc (grpM.inv (T.rep (T.idx b))), grpM.mul_left_inv, grpM.one_mul]
        exact S.mul_mem _ _ (S.inv_mem _ (T.sub_mem a)) (T.sub_mem b)
      · intro hmem
        have h1 : b = grpM.mul (T.rep (T.idx a)) (grpM.mul (T.sub a) (grpM.mul (grpM.inv a) b)) := by
          rw [← grpM.mul_assoc, ← T.decomp a, ← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul]
        rw [h1]
        exact (T.unique (T.idx a) _ (S.mul_mem _ _ (T.sub_mem a) hmem)).1.symm
    have hmem_iff : ∀ a : M, S.mem a ↔ T.idx a = T.idx grpM.one := fun a => by
      have h := hidx_eq grpM.one a
      rw [grp_inv_one grpM, grpM.one_mul] at h
      exact ⟨fun ha => (h.mpr ha).symm, fun hi => h.mp hi.symm⟩
    have hex_i1 : ∃ i1 : Fin k, i1 ≠ T.idx grpM.one := by
      by_cases h0 : (⟨0, by omega⟩ : Fin k) = T.idx grpM.one
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have := h.trans h0.symm
        exact absurd (congrArg Fin.val this) (Nat.one_ne_zero)
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hex_i1 with ⟨i1, hi1⟩
    let x := T.rep i1
    have hx_notS : ¬ S.mem x := by
      intro hx
      have hi := (hmem_iff x).mp hx
      have hrep : T.idx x = i1 := by
        have := (T.unique i1 grpM.one S.one_mem).1
        rwa [grpM.mul_one] at this
      exact hi1 (hrep.symm.trans hi)
    -- Show x^k ∈ S and {1, x, ..., x^(k-1)} are a transversal for S in grpM!
    have hpow_props : S.mem (grpPow grpM x k) ∧
        ∀ (r₁ r₂ : Fin k), r₁ ≠ r₂ → ¬ S.mem (grpM.mul (grpM.inv (grpPow grpM x r₁.1)) (grpPow grpM x r₂.1)) := by
      rcases hk23 with hk2 | hk3
      · subst hk2
        refine ⟨?_, ?_⟩
        · have := index2_contains_sq S T x
          change S.mem (grpM.mul x (grpM.mul x grpM.one))
          rwa [grpM.mul_one]
        · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hne hmem
          match r₁, hr₁, r₂, hr₂ with
          | 0, _, 0, _ => exact hne rfl
          | 0, _, 1, _ =>
            dsimp only [grpPow] at hmem
            rw [grp_inv_one grpM, grpM.one_mul, grpM.mul_one] at hmem
            exact hx_notS hmem
          | 1, _, 0, _ =>
            dsimp only [grpPow] at hmem
            rw [grpM.mul_one, grpM.mul_one] at hmem
            have := S.inv_mem _ hmem; rw [grp_inv_inv grpM] at this; exact hx_notS this
          | 1, _, 1, _ => exact hne rfl
      · subst hk3
        have hx2_notS : ¬ S.mem (grpM.mul x x) := by
          intro hx2
          -- Pick 3rd coset rep y
          have hex_i2 : ∃ i2 : Fin 3, i2 ≠ T.idx grpM.one ∧ i2 ≠ i1 := by
            have h0 := (T.idx grpM.one).2; have h1 := i1.2
            by_cases ha : (⟨0, by decide⟩ : Fin 3) ≠ T.idx grpM.one ∧ (⟨0, by decide⟩ : Fin 3) ≠ i1
            · exact ⟨⟨0, by decide⟩, ha⟩
            · by_cases hb : (⟨1, by decide⟩ : Fin 3) ≠ T.idx grpM.one ∧ (⟨1, by decide⟩ : Fin 3) ≠ i1
              · exact ⟨⟨1, by decide⟩, hb⟩
              · refine ⟨⟨2, by decide⟩, ?_, ?_⟩ <;> intro h <;>
                · have hne01 : (T.idx grpM.one).1 ≠ i1.1 := fun hv => hi1 (Fin.ext hv).symm
                  have h2v := congrArg Fin.val h
                  dsimp only at h2v
                  have : ¬ ((T.idx grpM.one).1 ≠ 0 ∧ i1.1 ≠ 0) := fun ⟨p1, p2⟩ =>
                    ha ⟨fun e => p1 (congrArg Fin.val e).symm, fun e => p2 (congrArg Fin.val e).symm⟩
                  have : ¬ ((T.idx grpM.one).1 ≠ 1 ∧ i1.1 ≠ 1) := fun ⟨p1, p2⟩ =>
                    hb ⟨fun e => p1 (congrArg Fin.val e).symm, fun e => p2 (congrArg Fin.val e).symm⟩
                  omega
          rcases hex_i2 with ⟨i2, hi2_0, hi2_1⟩
          let y := T.rep i2
          have hy_idx : T.idx y = i2 := by
            have := (T.unique i2 grpM.one S.one_mem).1; rwa [grpM.mul_one] at this
          have hx_idx : T.idx x = i1 := by
            have := (T.unique i1 grpM.one S.one_mem).1; rwa [grpM.mul_one] at this
          have hxy_ne1 : T.idx (grpM.mul x y) ≠ i1 := by
            intro h
            have hsm := (hidx_eq x (grpM.mul x y)).mp (hx_idx.trans h.symm)
            rw [← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at hsm
            exact hi2_0 (hy_idx.symm.trans ((hmem_iff y).mp hsm))
          have hxy_ne2 : T.idx (grpM.mul x y) ≠ i2 := by
            intro h
            have hsm := (hidx_eq y (grpM.mul x y)).mp (hy_idx.trans h.symm)
            have hnorm := hS_norm y _ hsm
            rw [← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul, grpM.mul_assoc,
              grpM.mul_right_inv, grpM.mul_one] at hnorm
            exact hx_notS hnorm
          have hxy_0 : T.idx (grpM.mul x y) = T.idx grpM.one := by
            have h1 := (T.idx (grpM.mul x y)).2; have h2 := (T.idx grpM.one).2
            have h3 := i1.2; have h4 := i2.2
            have ha : (T.idx (grpM.mul x y)).1 ≠ i1.1 := fun hv => hxy_ne1 (Fin.ext hv)
            have hb : (T.idx (grpM.mul x y)).1 ≠ i2.1 := fun hv => hxy_ne2 (Fin.ext hv)
            have hc : i1.1 ≠ (T.idx grpM.one).1 := fun hv => hi1 (Fin.ext hv)
            have hd : i2.1 ≠ (T.idx grpM.one).1 := fun hv => hi2_0 (Fin.ext hv)
            have he : i2.1 ≠ i1.1 := fun hv => hi2_1 (Fin.ext hv)
            exact Fin.ext (by omega)
          have hxy_S : S.mem (grpM.mul x y) := (hmem_iff _).mpr hxy_0
          have hy_xS : S.mem (grpM.mul (grpM.inv x) y) := by
            have h := S.mul_mem _ _ (S.inv_mem _ hx2) hxy_S
            rw [grp_inv_mul grpM, grpM.mul_assoc, ← grpM.mul_assoc (grpM.inv x) x,
              grpM.mul_left_inv, grpM.one_mul] at h
            exact h
          have := (hidx_eq x y).mpr hy_xS
          rw [hx_idx, hy_idx] at this
          exact hi2_1 this.symm
        have hx_idx : T.idx x = i1 := by
          have := (T.unique i1 grpM.one S.one_mem).1; rwa [grpM.mul_one] at this
        have hx2_ne1 : T.idx (grpM.mul x x) ≠ i1 := by
          intro h
          have hsm := (hidx_eq x (grpM.mul x x)).mp (hx_idx.trans h.symm)
          rw [← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at hsm
          exact hx_notS hsm
        have hx2_ne0 : T.idx (grpM.mul x x) ≠ T.idx grpM.one := fun h => hx2_notS ((hmem_iff _).mpr h)
        have hx3_S : S.mem (grpM.mul x (grpM.mul x x)) := by
          apply (hmem_iff _).mpr
          have hne1 : T.idx (grpM.mul x (grpM.mul x x)) ≠ i1 := by
            intro h
            have hsm := (hidx_eq x (grpM.mul x (grpM.mul x x))).mp (hx_idx.trans h.symm)
            rw [← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at hsm
            exact hx2_notS hsm
          have hne2 : T.idx (grpM.mul x (grpM.mul x x)) ≠ T.idx (grpM.mul x x) := by
            intro h
            have hsm := (hidx_eq (grpM.mul x x) (grpM.mul x (grpM.mul x x))).mp h.symm
            rw [grp_inv_mul grpM, grpM.mul_assoc, ← grpM.mul_assoc (grpM.inv x) x,
              grpM.mul_left_inv, grpM.one_mul, ← grpM.mul_assoc, grpM.mul_left_inv, grpM.one_mul] at hsm
            exact hx_notS hsm
          have h1 := (T.idx (grpM.mul x (grpM.mul x x))).2; have h2 := (T.idx grpM.one).2
          have h3 := i1.2; have h4 := (T.idx (grpM.mul x x)).2
          have ha : (T.idx (grpM.mul x (grpM.mul x x))).1 ≠ i1.1 := fun hv => hne1 (Fin.ext hv)
          have hb : (T.idx (grpM.mul x (grpM.mul x x))).1 ≠ (T.idx (grpM.mul x x)).1 := fun hv => hne2 (Fin.ext hv)
          have hc : i1.1 ≠ (T.idx grpM.one).1 := fun hv => hi1 (Fin.ext hv)
          have hd : (T.idx (grpM.mul x x)).1 ≠ (T.idx grpM.one).1 := fun hv => hx2_ne0 (Fin.ext hv)
          have he : (T.idx (grpM.mul x x)).1 ≠ i1.1 := fun hv => hx2_ne1 (Fin.ext hv)
          exact Fin.ext (by omega)
        refine ⟨?_, ?_⟩
        · change S.mem (grpM.mul x (grpM.mul x (grpM.mul x grpM.one)))
          rwa [grpM.mul_one]
        · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hne hmem
          match r₁, hr₁, r₂, hr₂ with
          | 0, _, 0, _ => exact hne rfl
          | 0, _, 1, _ =>
            dsimp only [grpPow] at hmem; rw [grp_inv_one grpM, grpM.one_mul, grpM.mul_one] at hmem
            exact hx_notS hmem
          | 0, _, 2, _ =>
            dsimp only [grpPow] at hmem; rw [grp_inv_one grpM, grpM.one_mul, grpM.mul_one] at hmem
            exact hx2_notS hmem
          | 1, _, 0, _ =>
            dsimp only [grpPow] at hmem; rw [grpM.mul_one, grpM.mul_one] at hmem
            have := S.inv_mem _ hmem; rw [grp_inv_inv grpM] at this; exact hx_notS this
          | 1, _, 1, _ => exact hne rfl
          | 1, _, 2, _ =>
            dsimp only [grpPow] at hmem; rw [grpM.mul_one, ← grpM.mul_assoc,
              grpM.mul_left_inv, grpM.one_mul] at hmem
            exact hx_notS hmem
          | 2, _, 0, _ =>
            dsimp only [grpPow] at hmem; rw [grpM.mul_one, grpM.mul_one] at hmem
            have := S.inv_mem _ hmem; rw [grp_inv_inv grpM] at this; exact hx2_notS this
          | 2, _, 1, _ =>
            dsimp only [grpPow] at hmem; rw [grpM.mul_one, grp_inv_mul grpM,
              grpM.mul_assoc, grpM.mul_left_inv, grpM.mul_one] at hmem
            have := S.inv_mem _ hmem; rw [grp_inv_inv grpM] at this; exact hx_notS this
          | 2, _, 2, _ => exact hne rfl
    rcases hpow_props with ⟨hxk_S, hpow_dist⟩
    -- Every element of grpM is uniquely x^r * f(g) for r : Fin k, g : SL23Elem!
    have hpow_surj : ∀ y : M, ∃ (r : Fin k) (g : SL23Elem), y = grpM.mul (grpPow grpM x r.1) (f.toFun g) := by
      let ψ : Fin k → Fin k := fun r => T.idx (grpPow grpM x r.1)
      have hψ_inj : Function.Injective ψ := fun r₁ r₂ heq => by
        by_contra hne
        exact hpow_dist r₁ r₂ hne ((hidx_eq _ _).mp heq)
      have hψ_surj := fin_inj_surj ψ hψ_inj
      intro y
      rcases hψ_surj (T.idx y) with ⟨r, hr⟩
      rcases (hidx_eq _ _).mp hr with ⟨g, hg⟩
      refine ⟨r, g, ?_⟩
      rw [hg, ← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul]
    rcases hxk_S with ⟨xk, hxk⟩
    -- Step C: Conjugation automorphism α of SL(2,3) by x, and sl23_aut_conj!
    have hconj_ex : ∀ g : SL23Elem, ∃ g' : SL23Elem, f.toFun g' = grpM.mul (grpM.mul x (f.toFun g)) (grpM.inv x) :=
      fun g => hS_norm x (f.toFun g) ⟨g, rfl⟩
    let α : GrpHom sl23Grp sl23Grp :=
      { toFun := fun g => Classical.choose (hconj_ex g)
        map_one := hf (by
          rw [Classical.choose_spec (hconj_ex sl23Grp.one), f.map_one, grpM.mul_one, grpM.mul_right_inv])
        map_mul := fun g₁ g₂ => hf (by
          rw [Classical.choose_spec (hconj_ex (sl23Grp.mul g₁ g₂)), f.map_mul, f.map_mul,
              Classical.choose_spec (hconj_ex g₁), Classical.choose_spec (hconj_ex g₂)]
          simp only [grpM.mul_assoc]
          rw [← grpM.mul_assoc (grpM.inv x) x, grpM.mul_left_inv, grpM.one_mul]) }
    have hα_spec : ∀ g : SL23Elem, f.toFun (α.toFun g) = grpM.mul (grpM.mul x (f.toFun g)) (grpM.inv x) :=
      fun g => Classical.choose_spec (hconj_ex g)
    have hα_inj : IsGrpEmbed α := fun g₁ g₂ h => by
      have h1 := congrArg f.toFun h
      rw [hα_spec, hα_spec] at h1
      have h2 := congrArg (fun z => grpM.mul z x) h1
      rw [grpM.mul_assoc, grpM.mul_left_inv, grpM.mul_one, grpM.mul_assoc, grpM.mul_left_inv, grpM.mul_one] at h2
      exact hf (grp_mul_left_cancel grpM h2)
    -- Step D: Extend sl23Rep2 to grpM!
    rcases exists_sqrt_neg_one hK with ⟨i, hi⟩
    have h2 := two_ne_zero_of_char0 hK
    let ρ := sl23Rep2 hi h2
    rcases sl23_aut_conj hK hi h2 α hα_inj with ⟨P, Pinv, hPPinv, hPinvP, hPconj⟩
    -- Iterate α^r: f(α^r(g)) = x^r * f(g) * (x^r)⁻¹ and ρ(α^r(g)) * P^r = P^r * ρ(g)
    have hPpow_conj : ∀ (r : Nat) (g : SL23Elem) (g' : SL23Elem),
        f.toFun g' = grpM.mul (grpM.mul (grpPow grpM x r) (f.toFun g)) (grpM.inv (grpPow grpM x r)) →
        matMul (ρ.mat g') (matPow2 P r) = matMul (matPow2 P r) (ρ.mat g) := by
      intro r
      induction r with
      | zero =>
        intro g g' hg'
        dsimp only [grpPow, matPow2] at hg' ⊢
        rw [grpM.one_mul, grp_inv_one grpM, grpM.mul_one] at hg'
        rw [hf hg', matMul_id_right, matMul_id_left]
      | succ r ih =>
        intro g g' hg'
        have hstep : f.toFun g' = grpM.mul (grpM.mul x (f.toFun (Classical.choose (hS_norm (grpPow grpM x r) (f.toFun g) ⟨g, rfl⟩)))) (grpM.inv x) := by
          rw [Classical.choose_spec (hS_norm (grpPow grpM x r) (f.toFun g) ⟨g, rfl⟩)]
          rw [hg']; dsimp only [grpPow]
          rw [grp_inv_mul grpM]; simp only [grpM.mul_assoc]
        let g1 := Classical.choose (hS_norm (grpPow grpM x r) (f.toFun g) ⟨g, rfl⟩)
        have hg1 : f.toFun g1 = grpM.mul (grpM.mul (grpPow grpM x r) (f.toFun g)) (grpM.inv (grpPow grpM x r)) :=
          Classical.choose_spec (hS_norm (grpPow grpM x r) (f.toFun g) ⟨g, rfl⟩)
        have hg'_eq : g' = α.toFun g1 := hf (by rw [hstep, hα_spec])
        rw [hg'_eq]; dsimp only [matPow2]
        rw [← matMul_assoc, hPconj g1, matMul_assoc, ih g g1 hg1, ← matMul_assoc]
    -- Apply Schur's lemma to ρ(xk⁻¹) * P^k
    have hcomm_xk : ∀ g : SL23Elem,
        matMul (matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k)) (ρ.mat g) =
        matMul (ρ.mat g) (matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k)) := by
      intro g
      let g' := sl23Grp.mul (sl23Grp.mul xk g) (sl23Grp.inv xk)
      have hg' : f.toFun g' = grpM.mul (grpM.mul (grpPow grpM x k) (f.toFun g)) (grpM.inv (grpPow grpM x k)) := by
        dsimp only [g']; rw [f.map_mul, f.map_mul, grpHom_inv f, hxk]
      have h1 := hPpow_conj k g g' hg'
      dsimp only [g'] at h1
      rw [ρ.map_mul, ρ.map_mul] at h1
      have h2' := congrArg (matMul (ρ.mat (sl23Grp.inv xk))) h1
      rw [← matMul_assoc, ← matMul_assoc, ← matMul_assoc, ← ρ.map_mul (sl23Grp.inv xk) xk,
          sl23Grp.mul_left_inv, ρ.map_one, matMul_id_left] at h2'
      calc matMul (matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k)) (ρ.mat g)
          = matMul (ρ.mat (sl23Grp.inv xk)) (matMul (matPow2 P k) (ρ.mat g)) := matMul_assoc _ _ _
        _ = matMul (matMul (ρ.mat g) (ρ.mat (sl23Grp.inv xk))) (matPow2 P k) := h2'.symm
        _ = matMul (ρ.mat g) (matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k)) := matMul_assoc _ _ _
    rcases schur_end hK (sl23Rep2_irred hi h2) (matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k)) hcomm_xk with ⟨c, hc⟩
    have hmat_c : matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k) = matScale c (matId 2) := by
      funext r j
      have h1 := congrFun (hc (stdBasis j)) r
      have hl : matVec (matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k)) (stdBasis j) r =
          matMul (ρ.mat (sl23Grp.inv xk)) (matPow2 P k) r j := by
        dsimp only [matVec]; rw [finSum_two]
        rcases j with ⟨jv, hjv⟩; match jv, hjv with
        | 0, _ => simp [stdBasis]
        | 1, _ => simp [stdBasis]
      rw [hl] at h1
      exact h1
    have hPk : matPow2 P k = matScale c (ρ.mat xk) := by
      have h1 := congrArg (matMul (ρ.mat xk)) hmat_c
      rw [← matMul_assoc, ← ρ.map_mul, sl23Grp.mul_right_inv, ρ.map_one, matMul_id_left,
          matMul_scale_right, matMul_id_right] at h1
      exact h1
    have hc_ne : c ≠ 0 := by
      intro hcz
      rw [hcz] at hPk
      have hdet0 : det2 (matPow2 P k) = 0 := by rw [hPk, det2_scale]; simp
      have hdetP_ne : det2 P ≠ 0 := by
        intro hz
        have h1 : det2 (matMul P Pinv) = 0 := by rw [det2_mul, hz, zero_mul]
        rw [hPPinv] at h1; dsimp only [det2, matId] at h1; simp at h1
      have hdetPow : ∀ n : Nat, det2 (matPow2 P n) ≠ 0 := by
        intro n; induction n with
        | zero => dsimp only [matPow2, det2, matId]; simp
        | succ n ihn => dsimp only [matPow2]; rw [det2_mul]; exact mul_ne_zero hdetP_ne ihn
      exact hdetPow k hdet0
    rcases exists_kth_root hK c k hk23 with ⟨μ, hμ⟩
    have hμ_ne : μ ≠ 0 := by
      intro hμ0; rw [hμ0] at hμ
      rcases hk23 with rfl | rfl <;> simp at hμ <;> exact hc_ne hμ.symm
    let Q := matScale μ⁻¹ P
    have hQk : matPow2 Q k = ρ.mat xk := by
      rcases hk23 with rfl | rfl
      · simp only [ite_true] at hμ
        have h1 : matPow2 Q 2 = matScale (μ⁻¹ * μ⁻¹) (matPow2 P 2) := by
          dsimp only [matPow2, Q]; rw [matMul_id_right, matMul_id_right, matMul_scale_left, matMul_scale_right, matScale_comp]
        rw [h1, hPk, matScale_comp, ← hμ]
        have hinv : μ⁻¹ * μ⁻¹ * (μ * μ) = 1 := by
          rw [mul_assoc, ← mul_assoc μ⁻¹ μ, inv_mul_cancel₀ hμ_ne, one_mul, inv_mul_cancel₀ hμ_ne]
        rw [hinv, matScale_one]
      · simp only [show (3 : Nat) ≠ 2 by decide, ite_false] at hμ
        have h1 : matPow2 Q 3 = matScale (μ⁻¹ * μ⁻¹ * μ⁻¹) (matPow2 P 3) := by
          dsimp only [matPow2, Q]
          rw [matMul_id_right, matMul_id_right, matMul_scale_left, matMul_scale_right,
              matMul_scale_left, matMul_scale_right, matMul_scale_right, matScale_comp, matScale_comp, mul_assoc]
        rw [h1, hPk, matScale_comp, ← hμ]
        have hinv : μ⁻¹ * μ⁻¹ * μ⁻¹ * (μ * μ * μ) = 1 := by
          calc μ⁻¹ * μ⁻¹ * μ⁻¹ * (μ * μ * μ)
              = (μ⁻¹ * μ) * (μ⁻¹ * μ) * (μ⁻¹ * μ) := by simp only [mul_assoc, mul_left_comm, mul_comm]
            _ = 1 := by rw [inv_mul_cancel₀ hμ_ne, one_mul, one_mul]
        rw [hinv, matScale_one]
    have hQpow_conj : ∀ (r : Nat) (g g' : SL23Elem),
        f.toFun g' = grpM.mul (grpM.mul (grpPow grpM x r) (f.toFun g)) (grpM.inv (grpPow grpM x r)) →
        matMul (ρ.mat g') (matPow2 Q r) = matMul (matPow2 Q r) (ρ.mat g) := by
      intro r
      induction r with
      | zero =>
        intro g g' hg'
        dsimp only [grpPow, matPow2] at hg' ⊢
        rw [grpM.one_mul, grp_inv_one grpM, grpM.mul_one] at hg'
        rw [hf hg', matMul_id_right, matMul_id_left]
      | succ r ih =>
        intro g g' hg'
        let g1 := Classical.choose (hS_norm (grpPow grpM x r) (f.toFun g) ⟨g, rfl⟩)
        have hg1 : f.toFun g1 = grpM.mul (grpM.mul (grpPow grpM x r) (f.toFun g)) (grpM.inv (grpPow grpM x r)) :=
          Classical.choose_spec (hS_norm (grpPow grpM x r) (f.toFun g) ⟨g, rfl⟩)
        have hg'_eq : g' = α.toFun g1 := hf (by
          rw [hα_spec, hg1, hg']; dsimp only [grpPow]
          rw [grp_inv_mul grpM]; simp only [grpM.mul_assoc])
        rw [hg'_eq]; dsimp only [matPow2, Q]
        rw [← matMul_assoc, matMul_scale_right, hPconj g1, ← matMul_scale_left, matMul_assoc, ih g g1 hg1, ← matMul_assoc]
    -- Define extended MatRep ρExt : MatRep K grpM 2
    let rOf : M → Fin k := fun y => Classical.choose (hpow_surj y)
    let gOf : M → SL23Elem := fun y => Classical.choose (Classical.choose_spec (hpow_surj y))
    have hdecomp_M : ∀ y : M, y = grpM.mul (grpPow grpM x (rOf y).1) (f.toFun (gOf y)) :=
      fun y => Classical.choose_spec (Classical.choose_spec (hpow_surj y))
    have hmat_unique : ∀ (r : Nat) (g : SL23Elem) (y : M),
        y = grpM.mul (grpPow grpM x r) (f.toFun g) →
        matMul (matPow2 Q (rOf y).1) (ρ.mat (gOf y)) = matMul (matPow2 Q r) (ρ.mat g) := by
      intro r
      -- Prove by strong induction on r (reducing mod k using x^k = f(xk) and Q^k = ρ(xk))
      have hred : ∀ (q : Nat) (r0 : Fin k) (g : SL23Elem),
          matMul (matPow2 Q (rOf (grpM.mul (grpPow grpM x (q * k + r0.1)) (f.toFun g))).1)
                 (ρ.mat (gOf (grpM.mul (grpPow grpM x (q * k + r0.1)) (f.toFun g)))) =
          matMul (matPow2 Q (q * k + r0.1)) (ρ.mat g) := by
        intro q
        induction q with
        | zero =>
          intro r0 g
          simp only [Nat.zero_mul, Nat.zero_add]
          let y := grpM.mul (grpPow grpM x r0.1) (f.toFun g)
          have hy := hdecomp_M y
          have hreq : rOf y = r0 := by
            by_contra hne
            apply hpow_dist (rOf y) r0 hne
            have h1 := congrArg (grpM.mul (grpM.inv (grpPow grpM x (rOf y).1))) hy
            dsimp only [y] at h1
            rw [← grpM.mul_assoc (grpM.inv (grpPow grpM x (rOf y).1)) (grpPow grpM x (rOf y).1),
                grpM.mul_left_inv, grpM.one_mul] at h1
            have h2 := congrArg (fun z => grpM.mul z (grpM.inv (f.toFun g))) h1
            rw [grpM.mul_assoc, grpM.mul_assoc, grpM.mul_right_inv, grpM.mul_one] at h2
            rw [h2]; exact S.mul_mem _ _ ⟨gOf y, rfl⟩ (S.inv_mem _ ⟨g, rfl⟩)
          rw [hreq] at hy ⊢
          have hgeq : gOf y = g := hf (grp_mul_left_cancel grpM hy.symm)
          rw [hgeq]
        | succ q ih =>
          intro r0 g
          have hpow_add : ∀ a b : Nat, grpPow grpM x (a + b) = grpM.mul (grpPow grpM x a) (grpPow grpM x b) := by
            intro a b; induction a with
            | zero => rw [Nat.zero_add]; dsimp only [grpPow]; rw [grpM.one_mul]
            | succ a iha => rw [Nat.succ_add]; dsimp only [grpPow]; rw [iha, grpM.mul_assoc]
          have hstep_eq : (q + 1) * k + r0.1 = (q * k + r0.1) + k := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm]
          rw [hstep_eq, hpow_add, grpM.mul_assoc, ← hxk, ← f.map_mul, ih r0 (sl23Grp.mul xk g),
              ρ.map_mul, ← hQk, ← matMul_assoc, ← matPow2_add]
      intro g y hy
      rw [hy]
      have hdiv : r = (r / k) * k + (r % k) := by
        rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.mod_add_div r k).symm
      rw [hdiv]
      exact hred (r / k) ⟨r % k, Nat.mod_lt r (by omega)⟩ g
    let ρExt : MatRep K grpM 2 :=
      { mat := fun y => matMul (matPow2 Q (rOf y).1) (ρ.mat (gOf y))
        map_one := by
          have h := hmat_unique 0 sl23Grp.one grpM.one (by dsimp only [grpPow]; rw [f.map_one, grpM.one_mul])
          rw [h]; dsimp only [matPow2]; rw [ρ.map_one, matMul_id_left]
        map_mul := fun y₁ y₂ => by
          let g1' := Classical.choose (hS_norm (grpPow grpM x (rOf y₂).1) (f.toFun (gOf y₁)) ⟨gOf y₁, rfl⟩)
          have hg1' : f.toFun g1' = grpM.mul (grpM.mul (grpPow grpM x (rOf y₂).1) (f.toFun (gOf y₁)))
              (grpM.inv (grpPow grpM x (rOf y₂).1)) :=
            Classical.choose_spec (hS_norm (grpPow grpM x (rOf y₂).1) (f.toFun (gOf y₁)) ⟨gOf y₁, rfl⟩)
          -- Actually we need x^{r2}⁻¹ * f(g1) * x^{r2} = f(g1'')!
          have hnorm_inv : S.mem (grpM.mul (grpM.inv (grpPow grpM x (rOf y₂).1))
              (grpM.mul (f.toFun (gOf y₁)) (grpPow grpM x (rOf y₂).1))) := by
            have := hS_norm (grpM.inv (grpPow grpM x (rOf y₂).1)) (f.toFun (gOf y₁)) ⟨gOf y₁, rfl⟩
            rwa [grp_inv_inv grpM, grpM.mul_assoc] at this
          rcases hnorm_inv with ⟨g1_conj, hg1_conj⟩
          have hconj_fwd : f.toFun (gOf y₁) = grpM.mul (grpM.mul (grpPow grpM x (rOf y₂).1) (f.toFun g1_conj))
              (grpM.inv (grpPow grpM x (rOf y₂).1)) := by
            rw [hg1_conj, ← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul, grpM.mul_assoc,
              grpM.mul_right_inv, grpM.mul_one]
          have hpow_add : ∀ a b : Nat, grpPow grpM x (a + b) = grpM.mul (grpPow grpM x a) (grpPow grpM x b) := by
            intro a b; induction a with
            | zero => rw [Nat.zero_add]; dsimp only [grpPow]; rw [grpM.one_mul]
            | succ a iha => rw [Nat.succ_add]; dsimp only [grpPow]; rw [iha, grpM.mul_assoc]
          have hmul_eq : grpM.mul y₁ y₂ = grpM.mul (grpPow grpM x ((rOf y₁).1 + (rOf y₂).1))
              (f.toFun (sl23Grp.mul g1_conj (gOf y₂))) := by
            calc grpM.mul y₁ y₂
                = grpM.mul (grpM.mul (grpPow grpM x (rOf y₁).1) (f.toFun (gOf y₁)))
                           (grpM.mul (grpPow grpM x (rOf y₂).1) (f.toFun (gOf y₂))) := by
                    rw [← hdecomp_M y₁, ← hdecomp_M y₂]
              _ = grpM.mul (grpPow grpM x (rOf y₁).1)
                           (grpM.mul (grpM.mul (f.toFun (gOf y₁)) (grpPow grpM x (rOf y₂).1)) (f.toFun (gOf y₂))) := by
                    simp only [grpM.mul_assoc]
              _ = grpM.mul (grpPow grpM x (rOf y₁).1)
                           (grpM.mul (grpM.mul (grpPow grpM x (rOf y₂).1) (f.toFun g1_conj)) (f.toFun (gOf y₂))) := by
                    congr 1; congr 1
                    rw [hconj_fwd, grpM.mul_assoc, grpM.mul_left_inv, grpM.mul_one]
              _ = grpM.mul (grpPow grpM x ((rOf y₁).1 + (rOf y₂).1)) (f.toFun (sl23Grp.mul g1_conj (gOf y₂))) := by
                    rw [hpow_add, f.map_mul]; simp only [grpM.mul_assoc]
          rw [hmat_unique ((rOf y₁).1 + (rOf y₂).1) (sl23Grp.mul g1_conj (gOf y₂)) (grpM.mul y₁ y₂) hmul_eq,
              matPow2_add, ρ.map_mul, matMul_assoc, ← matMul_assoc (matPow2 Q (rOf y₂).1),
              ← hQpow_conj (rOf y₂).1 g1_conj (gOf y₁) hconj_fwd, matMul_assoc, matMul_assoc] }
    have hρExt_f : ∀ g : SL23Elem, ρExt.mat (f.toFun g) = ρ.mat g := fun g => by
      dsimp only [ρExt]
      have h := hmat_unique 0 g (f.toFun g) (by dsimp only [grpPow]; rw [grpM.one_mul])
      rw [h]; dsimp only [matPow2]; rw [matMul_id_left]
    have hρExt_irred : IsIrred ρExt := by
      refine ⟨by decide, fun W hW => ?_⟩
      apply (sl23Rep2_irred hi h2).2 W
      intro g v hv
      rw [← hρExt_f g]; exact hW (f.toFun g) v hv
    -- Apply IsMGroup K grpM to ρExt!
    rcases hM 2 ρExt hρExt_irred with ⟨H, mH, TH, χ, ρ_ind, hρ_ind, ⟨iso⟩⟩
    have hmH_eq : mH = 2 := (repIso_dim_eq iso).symm
    subst hmH_eq
    -- Case split: S ⊆ H or S ⊈ H
    by_cases hSH : ∀ g : SL23Elem, H.mem (f.toFun g)
    · -- S ⊆ H: indRep H TH χ restricted to S preserves span(e₀), contradicting sl23Rep2_irred!
      let W0 : VecSubspace K 2 :=
        { mem := fun v => iso.toFun v ⟨1, by decide⟩ = 0
          zero_mem := by
            have hz : iso.toFun vecZero = vecZero := by
              have h := iso.map_smul 0 vecZero
              have h0 : vecScale (0 : K) (vecZero (K := K) (d := 2)) = vecZero := by funext j; simp [vecScale, vecZero]
              rw [h0] at h; rw [h]; funext j; simp [vecScale, vecZero]
            rw [hz]; rfl
          add_mem := fun u v hu hv => by
            rw [iso.map_add]; dsimp only [vecAdd]; rw [hu, hv, add_zero]
          smul_mem := fun c v hv => by
            rw [iso.map_smul]; dsimp only [vecScale]; rw [hv, mul_zero] }
      have hW0_inv : IsGInvSubspace ρ W0 := by
        intro g v hv
        dsimp only [W0] at hv ⊢
        rw [← hρExt_f g, iso.intertwine (f.toFun g) v]
        dsimp only [indRep, matVec]
        rw [finSum_two]
        -- Check entry (1, 0) of indRep (f g) is 0 because r1⁻¹ * f(g) * r0 ∉ H?
        -- Wait: indRep matrix (i, j) is nonzero iff r_i⁻¹ * g * r_j ∈ H!
        -- For i = 1, j = 0: r_1⁻¹ * f(g) * r_0 = (r_1⁻¹ * f(g) * r_1) * (r_1⁻¹ * r_0).
        -- Since S is normal and S ⊆ H, r_1⁻¹ * f(g) * r_1 ∈ S ⊆ H.
        -- If r_1⁻¹ * f(g) * r_0 ∈ H, then r_1⁻¹ * r_0 ∈ H, contradicting TH.unique!
        have hnotH : ¬ H.mem (grpM.mul (grpM.inv (TH.rep ⟨1, by decide⟩))
            (grpM.mul (f.toFun g) (TH.rep ⟨0, by decide⟩))) := by
          intro hmem
          have hconj : H.mem (grpM.mul (grpM.inv (TH.rep ⟨1, by decide⟩))
              (grpM.mul (f.toFun g) (TH.rep ⟨1, by decide⟩))) := by
            have hns := hS_norm (grpM.inv (TH.rep ⟨1, by decide⟩)) (f.toFun g) ⟨g, rfl⟩
            rw [grp_inv_inv grpM, grpM.mul_assoc] at hns
            rcases hns with ⟨g', hg'⟩
            rw [← hg']; exact hSH g'
          have h01 : H.mem (grpM.mul (grpM.inv (TH.rep ⟨1, by decide⟩)) (TH.rep ⟨0, by decide⟩)) := by
            have := H.mul_mem _ _ (H.inv_mem _ hconj) hmem
            rw [grp_inv_mul grpM, grp_inv_mul grpM, grp_inv_inv grpM, grpM.mul_assoc, grpM.mul_assoc,
                ← grpM.mul_assoc (TH.rep ⟨1, by decide⟩), grpM.mul_right_inv, grpM.one_mul,
                ← grpM.mul_assoc (grpM.inv (f.toFun g)), grpM.mul_left_inv, grpM.one_mul] at this
            exact this
          have hu1 := (TH.unique ⟨1, by decide⟩ _ h01).1
          rw [← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul] at hu1
          have hu0 := (TH.unique ⟨0, by decide⟩ grpM.one H.one_mem).1
          rw [grpM.mul_one] at hu0
          exact absurd (hu1.symm.trans hu0) (by decide)
        -- Also for i = 1, j = 1: iso.toFun v 1 = 0!
        rw [hv, mul_zero, add_zero]
        have h10 : indMat H TH χ (f.toFun g) ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
          dsimp only [indMat]
          split_ifs with h
          · exfalso
            apply hnotH
            have hde := TH.decomp (grpM.mul (f.toFun g) (TH.rep ⟨0, by decide⟩))
            rw [h] at hde
            have h1 := congrArg (grpM.mul (grpM.inv (TH.rep ⟨1, by decide⟩))) hde
            rw [← grpM.mul_assoc (grpM.inv (TH.rep ⟨1, by decide⟩)) (TH.rep ⟨1, by decide⟩),
                grpM.mul_left_inv, grpM.one_mul] at h1
            rw [h1]; exact TH.sub_mem _
          · rfl
        rw [hρ_ind (f.toFun g), h10, zero_mul]
      rcases (sl23Rep2_irred hi h2).2 W0 hW0_inv with htriv | htop
      · have hmem0 : W0.mem (iso.invFun (stdBasis ⟨0, by decide⟩)) := by
          dsimp only [W0]; rw [iso.right_inv]; simp [stdBasis]
        have hz := htriv _ hmem0
        have h1 := congrArg iso.toFun hz
        rw [iso.right_inv] at h1
        have h00 := congrFun h1 ⟨0, by decide⟩
        have htz : iso.toFun vecZero = vecZero := by
          have h := iso.map_smul 0 vecZero
          have h0 : vecScale (0 : K) (vecZero (K := K) (d := 2)) = vecZero := by funext j; simp [vecScale, vecZero]
          rw [h0] at h; rw [h]; funext j; simp [vecScale, vecZero]
        rw [htz] at h00
        simp [stdBasis, vecZero] at h00
      · have hmem1 : W0.mem (iso.invFun (stdBasis ⟨1, by decide⟩)) := htop _
        dsimp only [W0] at hmem1
        rw [iso.right_inv] at hmem1
        simp [stdBasis] at hmem1
    · -- S ⊈ H: pull H back to an index-2 subgroup of SL(2,3), contradicting sl23_no_index2!
      have hex : ∃ g0 : SL23Elem, ¬ H.mem (f.toFun g0) := by
        by_contra hno; apply hSH; intro g; by_contra hg; exact hno ⟨g, hg⟩
      rcases hex with ⟨g0, hg0⟩
      let HS : Subgroup sl23Grp :=
        { mem := fun g => H.mem (f.toFun g)
          one_mem := by rw [f.map_one]; exact H.one_mem
          mul_mem := fun a b ha hb => by rw [f.map_mul]; exact H.mul_mem _ _ ha hb
          inv_mem := fun a ha => by rw [grpHom_inv f]; exact H.inv_mem _ ha }
      have hH_idx : ∀ a b : M, TH.idx a = TH.idx b ↔ H.mem (grpM.mul (grpM.inv a) b) := by
        intro a b; constructor
        · intro hab
          rw [TH.decomp a, TH.decomp b, hab, grp_inv_mul grpM, grpM.mul_assoc,
            ← grpM.mul_assoc (grpM.inv (TH.rep (TH.idx b))), grpM.mul_left_inv, grpM.one_mul]
          exact H.mul_mem _ _ (H.inv_mem _ (TH.sub_mem a)) (TH.sub_mem b)
        · intro hmem
          have h1 : b = grpM.mul (TH.rep (TH.idx a)) (grpM.mul (TH.sub a) (grpM.mul (grpM.inv a) b)) := by
            rw [← grpM.mul_assoc, ← TH.decomp a, ← grpM.mul_assoc, grpM.mul_right_inv, grpM.one_mul]
          rw [h1]
          exact (TH.unique (TH.idx a) _ (H.mul_mem _ _ (TH.sub_mem a) hmem)).1.symm
      have hH_mem : ∀ a : M, H.mem a ↔ TH.idx a = TH.idx grpM.one := fun a => by
        have h := hH_idx grpM.one a
        rw [grp_inv_one grpM, grpM.one_mul] at h
        exact ⟨fun ha => (h.mpr ha).symm, fun hi => h.mp hi.symm⟩
      let TS : Transversal HS 2 :=
        { rep := fun j => if j.1 = 0 then sl23Grp.one else g0
          idx := fun g => if HS.mem g then ⟨0, by decide⟩ else ⟨1, by decide⟩
          sub := fun g => if HS.mem g then g else sl23Grp.mul (sl23Grp.inv g0) g
          sub_mem := fun g => by
            by_cases hg : HS.mem g
            · simp [hg]
            · simp only [hg, ↓reduceIte]; dsimp only [HS]
              rw [f.map_mul, grpHom_inv f]
              apply (hH_idx (f.toFun g0) (f.toFun g)).mp
              have h01 : ∀ i : Fin 2, i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := fun ⟨v, hv⟩ => by
                cases v with | zero => left; rfl | succ v' => right; exact Fin.ext (by dsimp only; omega)
              have hne1 : TH.idx (f.toFun g0) ≠ TH.idx grpM.one := fun h => hg0 ((hH_mem _).mpr h)
              have hne2 : TH.idx (f.toFun g) ≠ TH.idx grpM.one := fun h => hg ((hH_mem _).mpr h)
              rcases h01 (TH.idx grpM.one) with h0 | h0 <;>
              rcases h01 (TH.idx (f.toFun g0)) with h1 | h1 <;>
              rcases h01 (TH.idx (f.toFun g)) with h2' | h2' <;>
                first | exact h1.trans h2'.symm | exact absurd (h1.trans h0.symm) hne1 |
                  exact absurd (h2'.trans h0.symm) hne2
          decomp := fun g => by
            by_cases hg : HS.mem g
            · simp only [hg, ↓reduceIte, sl23Grp.one_mul]
            · simp only [hg, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, ← sl23Grp.mul_assoc,
                sl23Grp.mul_right_inv, sl23Grp.one_mul]
          unique := fun j h hh => by
            rcases j with ⟨jv, hjv⟩
            match jv, hjv with
            | 0, _ => simp [hh, sl23Grp.one_mul]
            | 1, _ =>
              have hnh : ¬ HS.mem (sl23Grp.mul g0 h) := by
                intro hmem
                have := HS.mul_mem _ _ hmem (HS.inv_mem _ hh)
                rw [sl23Grp.mul_assoc, sl23Grp.mul_right_inv, sl23Grp.mul_one] at this
                exact hg0 this
              simp [hnh, ← sl23Grp.mul_assoc, sl23Grp.mul_left_inv, sl23Grp.one_mul] }
      exact sl23_no_index2 HS ⟨TS⟩
  omega

end OMA.P_mo_23114

-- ============================================================================
-- Section 7: Final Assembly
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_23114.main :=
  fun _ _ hK =>
    ⟨OMA.P_mo_23114.part1_quotient,
     OMA.P_mo_23114.part1_prod hK,
     OMA.P_mo_23114.part1_abelian hK,
     OMA.P_mo_23114.part1_abelian_prime_index hK,
     OMA.P_mo_23114.part1_wreath_prime hK,
     OMA.P_mo_23114.part1_irred_index,
     OMA.P_mo_23114.kaloujnine_krasner,
     OMA.P_mo_23114.dade_embed_over hK,
     OMA.P_mo_23114.dade_embed hK,
     OMA.P_mo_23114.sl23_prime_series,
     OMA.P_mo_23114.sl23_no_index2,
     OMA.P_mo_23114.sl23_not_mgroup hK,
     OMA.P_mo_23114.sl23_lower_bound hK,
     OMA.P_mo_23114.sl23_upper_bound hK⟩
