import OMAStatements.S_mo_331413

/-!
# Proof of MO-331413: On the definition of Tor over differential graded algebras

Purely constructive proof (zero `Classical.choice`, zero `structure`/`class`) of the MO-331413
main theorem.
-/

namespace OMA.P_mo_331413

open OMA.S_mo_331413

section AbHelpers

variable {A B : Type} (add : A → A → A) (neg : A → A) (zero : A)

private theorem ab_add_zero (hA : IsAbGroup A add neg zero) (x : A) : add x zero = x := by
  rw [hA.2.1, hA.2.2.1]

private theorem ab_add_neg (hA : IsAbGroup A add neg zero) (x : A) : add x (neg x) = zero := by
  rw [hA.2.1, hA.2.2.2]

private theorem ab_left_cancel (hA : IsAbGroup A add neg zero) {x y z : A}
    (h : add x y = add x z) : y = z := by
  have h1 := congrArg (add (neg x)) h
  rw [← hA.1, ← hA.1, hA.2.2.2, hA.2.2.1, hA.2.2.1] at h1
  exact h1

private theorem ab_neg_zero (hA : IsAbGroup A add neg zero) : neg zero = zero := by
  apply ab_left_cancel add neg zero hA (x := zero)
  rw [ab_add_neg add neg zero hA, hA.2.2.1]

private theorem ab_neg_neg (hA : IsAbGroup A add neg zero) (x : A) : neg (neg x) = x := by
  apply ab_left_cancel add neg zero hA (x := neg x)
  rw [ab_add_neg add neg zero hA, hA.2.2.2]

private theorem ab_neg_add (hA : IsAbGroup A add neg zero) (x y : A) :
    neg (add x y) = add (neg x) (neg y) := by
  apply ab_left_cancel add neg zero hA (x := add x y)
  rw [ab_add_neg add neg zero hA]
  calc
    zero = add zero zero := (hA.2.2.1 zero).symm
    _ = add (add x (neg x)) (add y (neg y)) := by
      rw [ab_add_neg add neg zero hA x, ab_add_neg add neg zero hA y]
    _ = add x (add (neg x) (add y (neg y))) := hA.1 x (neg x) (add y (neg y))
    _ = add x (add (add (neg x) y) (neg y)) := by rw [← hA.1 (neg x) y (neg y)]
    _ = add x (add (add y (neg x)) (neg y)) := by rw [hA.2.1 (neg x) y]
    _ = add x (add y (add (neg x) (neg y))) := by rw [hA.1 y (neg x) (neg y)]
    _ = add (add x y) (add (neg x) (neg y)) := (hA.1 x y (add (neg x) (neg y))).symm

private theorem ab_hom_zero {addA : A → A → A} {negA : A → A} {zeroA : A}
    {addB : B → B → B} {negB : B → B} {zeroB : B}
    (hA : IsAbGroup A addA negA zeroA) (hB : IsAbGroup B addB negB zeroB)
    {f : A → B} (hf : IsAbHom addA addB f) : f zeroA = zeroB := by
  apply ab_left_cancel addB negB zeroB hB (x := f zeroA)
  rw [← hf zeroA zeroA, hA.2.2.1, ab_add_zero addB negB zeroB hB]

private theorem ab_hom_neg {addA : A → A → A} {negA : A → A} {zeroA : A}
    {addB : B → B → B} {negB : B → B} {zeroB : B}
    (hA : IsAbGroup A addA negA zeroA) (hB : IsAbGroup B addB negB zeroB)
    {f : A → B} (hf : IsAbHom addA addB f) (x : A) : f (negA x) = negB (f x) := by
  apply ab_left_cancel addB negB zeroB hB (x := f x)
  rw [← hf x (negA x), ab_add_neg addA negA zeroA hA, ab_hom_zero hA hB hf,
      ab_add_neg addB negB zeroB hB]

private theorem ab_eq_neg_of_add_zero (hA : IsAbGroup A add neg zero) {x y : A}
    (h : add x y = zero) : x = neg y := by
  apply ab_left_cancel add neg zero hA (x := y)
  rw [hA.2.1 y x, h, ab_add_neg add neg zero hA]

private theorem ab_eq_zero_of_neg_zero (hA : IsAbGroup A add neg zero) {x : A}
    (h : neg x = zero) : x = zero := by
  have h1 := congrArg neg h
  rw [ab_neg_neg add neg zero hA, ab_neg_zero add neg zero hA] at h1
  exact h1

private theorem ab_sub_eq_iff (hA : IsAbGroup A add neg zero) (a b c : A) :
    add a (neg b) = c ↔ a = add b c := by
  constructor
  · intro h
    calc
      a = add a zero := (ab_add_zero add neg zero hA a).symm
      _ = add a (add (neg b) b) := by rw [hA.2.2.2]
      _ = add (add a (neg b)) b := (hA.1 a (neg b) b).symm
      _ = add c b := by rw [h]
      _ = add b c := hA.2.1 c b
  · intro h
    rw [h, hA.2.1 b c, hA.1 c b (neg b), ab_add_neg add neg zero hA, ab_add_zero add neg zero hA]

private theorem ab_hom_signAct {addA : A → A → A} {negA : A → A} {zeroA : A}
    {addB : B → B → B} {negB : B → B} {zeroB : B}
    (hA : IsAbGroup A addA negA zeroA) (hB : IsAbGroup B addB negB zeroB)
    {f : A → B} (hf : IsAbHom addA addB f) (k : Nat) (x : A) :
    f (signAct negA k x) = signAct negB k (f x) := by
  unfold signAct
  split
  · rfl
  · exact ab_hom_neg hA hB hf x

private theorem ab_signAct_succ (hA : IsAbGroup A add neg zero) (k : Nat) (x : A) :
    signAct neg (k + 1) x = neg (signAct neg k x) := by
  unfold signAct
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg add neg zero hA]

private theorem ab_signAct_add (hA : IsAbGroup A add neg zero) (k : Nat) (x y : A) :
    signAct neg k (add x y) = add (signAct neg k x) (signAct neg k y) := by
  unfold signAct
  split
  · rfl
  · exact ab_neg_add add neg zero hA x y

private theorem ab_signAct_comp (hA : IsAbGroup A add neg zero) (j k : Nat) (x : A) :
    signAct neg (j + k) x = signAct neg j (signAct neg k x) := by
  unfold signAct
  by_cases hj : j % 2 = 0
  · by_cases hk : k % 2 = 0
    · have hjk : (j + k) % 2 = 0 := by omega
      rw [if_pos hjk, if_pos hk, if_pos hj]
    · have hjk : (j + k) % 2 ≠ 0 := by omega
      rw [if_neg hjk, if_neg hk, if_pos hj]
  · by_cases hk : k % 2 = 0
    · have hjk : (j + k) % 2 ≠ 0 := by omega
      rw [if_neg hjk, if_pos hk, if_neg hj]
    · have hjk : (j + k) % 2 = 0 := by omega
      rw [if_pos hjk, if_neg hk, if_neg hj, ab_neg_neg add neg zero hA]

end AbHelpers

section Part1

private theorem part1_tot {A : Type} (add : A → A → A) (neg : A → A) (zero : A) (dh dv : A → A)
    (hA : IsAbGroup A add neg zero) (hdh : IsAbHom add add dh) (hdv : IsAbHom add add dv)
    (hdh2 : ∀ x, dh (dh x) = zero) (hdv2 : ∀ x, dv (dv x) = zero)
    (hanti : ∀ x, add (dh (dv x)) (dv (dh x)) = zero) :
    let dtot := fun x => add (dh x) (dv x)
    (∀ x, dtot (dtot x) = zero) ∧
    ((∀ x, dv x = zero) → ∀ x, dtot x = dh x) := by
  constructor
  · intro x
    change add (dh (add (dh x) (dv x))) (dv (add (dh x) (dv x))) = zero
    rw [hdh (dh x) (dv x), hdv (dh x) (dv x), hdh2 x, hdv2 x,
        hA.2.2.1, ab_add_zero add neg zero hA, hanti x]
  · intro hdv0 x
    change add (dh x) (dv x) = dh x
    rw [hdv0 x, ab_add_zero add neg zero hA]

private theorem part1_koszul (C : Nat → Nat → Type)
    (add : ∀ p q, C p q → C p q → C p q)
    (neg : ∀ p q, C p q → C p q)
    (zero : ∀ p q, C p q)
    (dh : ∀ p q, C (p + 1) q → C p q)
    (dv : ∀ p q, C p (q + 1) → C p q)
    (hC : ∀ p q, IsAbGroup (C p q) (add p q) (neg p q) (zero p q))
    (hdh : ∀ p q, IsAbHom (add (p + 1) q) (add p q) (dh p q))
    (hcomm : ∀ p q x, dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (p q : Nat) (x : C (p + 1) (q + 1)) :
    add p q
      (dh p q (signAct (neg (p + 1) q) (p + 1) (dv (p + 1) q x)))
      (signAct (neg p q) p (dv p q (dh p (q + 1) x))) =
    zero p q := by
  rw [ab_hom_signAct (hC (p + 1) q) (hC p q) (hdh p q) (p + 1) (dv (p + 1) q x)]
  rw [hcomm p q x, ab_signAct_succ (add p q) (neg p q) (zero p q) (hC p q)]
  exact (hC p q).2.2.2 _

private theorem part1_leibniz {R N M T : Type}
    (tadd : T → T → T) (tneg : T → T) (tzero : T)
    (actR : N → R → N) (actL : R → M → M)
    (dR : R → R) (dN : N → N) (dM : M → M)
    (degN : N → Nat) (degR : R → Nat)
    (tens : N → M → T)
    (hT : IsAbGroup T tadd tneg tzero)
    (hbal : ∀ n r m, tens (actR n r) m = tens n (actL r m))
    (hLeibN : ∀ n r m,
      tens (dN (actR n r)) m =
        tadd (tens (actR (dN n) r) m) (signAct tneg (degN n) (tens (actR n (dR r)) m)))
    (hLeibM : ∀ n r m,
      tens n (dM (actL r m)) =
        tadd (tens n (actL (dR r) m)) (signAct tneg (degR r) (tens n (actL r (dM m)))))
    (hdeg : ∀ n r, degN (actR n r) = degN n + degR r)
    (n : N) (r : R) (m : M) :
    tadd (tens (dN (actR n r)) m) (signAct tneg (degN (actR n r)) (tens (actR n r) (dM m))) =
    tadd (tens (dN n) (actL r m)) (signAct tneg (degN n) (tens n (dM (actL r m)))) := by
  rw [hLeibN n r m, hdeg n r, hbal (dN n) r m, hbal n (dR r) m, hbal n r (dM m)]
  rw [hLeibM n r m, ab_signAct_add tadd tneg tzero hT (degN n)]
  rw [ab_signAct_comp tadd tneg tzero hT (degN n) (degR r)]
  exact hT.1 _ _ _

end Part1

section Part2And3

private theorem twoTerm_id_acyclic {G : Type} (gzero : G) :
    IsAcyclic (twoTermZero gzero) (twoTermDiff gzero (fun x => x)) := by
  constructor
  · intro x
    exact ⟨x, rfl⟩
  · intro n x hx
    cases n with
    | zero => exact ⟨(), hx.symm⟩
    | succ k =>
      cases k with
      | zero => exact ⟨(), rfl⟩
      | succ _ => exact ⟨(), rfl⟩

private theorem part2_proof :
    IsAcyclic (twoTermZero (0 : Int)) (twoTermDiff (0 : Int) (fun x => x)) ∧
    (∃ x : twoTerm Int 0, x ≠ twoTermZero (0 : Int) 0) ∧
    (∃ x : twoTerm Int 1, x ≠ twoTermZero (0 : Int) 1) :=
  ⟨twoTerm_id_acyclic (0 : Int), ⟨(1 : Int), by change (1 : Int) ≠ 0; decide⟩, ⟨(1 : Int), by change (1 : Int) ≠ 0; decide⟩⟩

private theorem part3_proof :
    IsAcyclic (twoTermZero (0 : Fin 2)) (twoTermDiff (0 : Fin 2) (fun x => x)) ∧
    (∀ n (x : twoTerm (Fin 2) (n + 1)), twoTermDiff (0 : Fin 2) (fun _ => 0) n x = twoTermZero (0 : Fin 2) n) ∧
    (∃ x : twoTerm (Fin 2) 0,
      ∀ y : twoTerm (Fin 2) 1, twoTermDiff (0 : Fin 2) (fun _ => 0) 0 y ≠ x) ∧
    (∃ x : twoTerm (Fin 2) 1,
      twoTermDiff (0 : Fin 2) (fun _ => 0) 0 x = twoTermZero (0 : Fin 2) 0 ∧
      ∀ y : twoTerm (Fin 2) 2, twoTermDiff (0 : Fin 2) (fun _ => 0) 1 y ≠ x) := by
  refine ⟨twoTerm_id_acyclic (0 : Fin 2), ?_, ?_, ?_⟩
  · intro n x
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => rfl
  · exact ⟨(1 : Fin 2), fun _ => by change (0 : Fin 2) ≠ 1; decide⟩
  · exact ⟨(1 : Fin 2), rfl, fun _ => by change (0 : Fin 2) ≠ 1; decide⟩

end Part2And3

section Part4

private theorem part4_homotopy (A B : Nat → Type)
    (addA : ∀ n, A n → A n → A n) (negA : ∀ n, A n → A n) (zeroA : ∀ n, A n) (dA : ∀ n, A (n + 1) → A n)
    (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n) (zeroB : ∀ n, B n) (dB : ∀ n, B (n + 1) → B n)
    (f g : ∀ n, A n → B n) (s : ∀ n, A n → B (n + 1))
    (hA : ∀ n, IsAbGroup (A n) (addA n) (negA n) (zeroA n))
    (hB : ∀ n, IsAbGroup (B n) (addB n) (negB n) (zeroB n))
    (hht : IsChainHomotopy addB negB dA dB f g s)
    (hs : ∀ n, IsAbHom (addA n) (addB (n + 1)) (s n)) :
    (∀ x : A 0, ∃ y : B 1, addB 0 (f 0 x) (negB 0 (g 0 x)) = dB 0 y) ∧
    (∀ n (x : A (n + 1)), dA n x = zeroA n →
      ∃ y : B (n + 2), addB (n + 1) (f (n + 1) x) (negB (n + 1) (g (n + 1) x)) = dB (n + 1) y) := by
  constructor
  · intro x
    exact ⟨s 0 x, hht.1 x⟩
  · intro n x hx
    refine ⟨s (n + 1) x, ?_⟩
    rw [hht.2 n x, hx, ab_hom_zero (hA n) (hB (n + 1)) (hs n), ab_add_zero (addB (n + 1)) (negB (n + 1)) (zeroB (n + 1)) (hB (n + 1))]

private theorem part4_cone_sq (A B : Nat → Type)
    (addA : ∀ n, A n → A n → A n) (negA : ∀ n, A n → A n) (zeroA : ∀ n, A n) (dA : ∀ n, A (n + 1) → A n)
    (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n) (zeroB : ∀ n, B n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n)
    (hA : IsChainComplex A addA negA zeroA dA)
    (hB : IsChainComplex B addB negB zeroB dB)
    (hf : IsChainMap addA addB dA dB f) :
    ∀ n (x : coneObj A B (n + 2)),
      coneDiff addB negA dA dB f n (coneDiff addB negA dA dB f (n + 1) x) =
        coneZero zeroA zeroB n := by
  intro n x
  cases n with
  | zero =>
    change addB 0 (f 0 (negA 0 (dA 0 x.1))) (dB 0 (addB 1 (f 1 x.1) (dB 1 x.2))) = zeroB 0
    rw [ab_hom_neg (hA.1 0) (hB.1 0) (hf.1 0) (dA 0 x.1), hf.2 0 x.1]
    rw [hB.2.1 0 (f 1 x.1) (dB 1 x.2), hB.2.2 0 x.2, ab_add_zero (addB 0) (negB 0) (zeroB 0) (hB.1 0)]
    exact (hB.1 0).2.2.2 _
  | succ k =>
    change (negA k (dA k (negA (k + 1) (dA (k + 1) x.1))),
            addB (k + 1) (f (k + 1) (negA (k + 1) (dA (k + 1) x.1)))
              (dB (k + 1) (addB (k + 2) (f (k + 2) x.1) (dB (k + 2) x.2)))) =
      (zeroA k, zeroB (k + 1))
    apply Prod.ext
    · rw [ab_hom_neg (hA.1 (k + 1)) (hA.1 k) (hA.2.1 k) (dA (k + 1) x.1)]
      rw [ab_neg_neg (addA k) (negA k) (zeroA k) (hA.1 k), hA.2.2 k x.1]
    · rw [ab_hom_neg (hA.1 (k + 1)) (hB.1 (k + 1)) (hf.1 (k + 1)) (dA (k + 1) x.1), hf.2 (k + 1) x.1]
      rw [hB.2.1 (k + 1) (f (k + 2) x.1) (dB (k + 2) x.2), hB.2.2 (k + 1) x.2,
          ab_add_zero (addB (k + 1)) (negB (k + 1)) (zeroB (k + 1)) (hB.1 (k + 1))]
      exact (hB.1 (k + 1)).2.2.2 _

private theorem part4_cone_qis (A B : Nat → Type)
    (addA : ∀ n, A n → A n → A n) (negA : ∀ n, A n → A n) (zeroA : ∀ n, A n) (dA : ∀ n, A (n + 1) → A n)
    (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n) (zeroB : ∀ n, B n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n)
    (hA : IsChainComplex A addA negA zeroA dA)
    (hB : IsChainComplex B addB negB zeroB dB)
    (hf : IsChainMap addA addB dA dB f) :
    IsQuasiIso addB negB zeroA zeroB dA dB f ↔
      IsAcyclic (coneZero zeroA zeroB) (coneDiff addB negA dA dB f) := by
  constructor
  · rintro ⟨hinj0, hinjS, hsurj0, hsurjS⟩
    constructor
    · intro b
      rcases hsurj0 b with ⟨a, b', hab⟩
      refine ⟨(a, b'), ?_⟩
      change addB 0 (f 0 a) (dB 0 b') = b
      exact ((ab_sub_eq_iff (addB 0) (negB 0) (zeroB 0) (hB.1 0) b (f 0 a) (dB 0 b')).mp hab).symm
    · intro n x hx
      cases n with
      | zero =>
        rcases x with ⟨a, b⟩
        change addB 0 (f 0 a) (dB 0 b) = zeroB 0 at hx
        have hfb : f 0 a = dB 0 (negB 1 b) := by
          rw [ab_hom_neg (hB.1 1) (hB.1 0) (hB.2.1 0) b]
          exact ab_eq_neg_of_add_zero (addB 0) (negB 0) (zeroB 0) (hB.1 0) hx
        rcases hinj0 a ⟨negB 1 b, hfb⟩ with ⟨a₁, ha₁⟩
        have hdb1 : dB 0 (addB 1 b (f 1 a₁)) = zeroB 0 := by
          rw [hB.2.1 0 b (f 1 a₁), ← hf.2 0 a₁, ← ha₁, (hB.1 0).2.1, hx]
        rcases hsurjS 0 (addB 1 b (f 1 a₁)) hdb1 with ⟨a₂, b', ha₂, hb'⟩
        refine ⟨(addA 1 a₂ (negA 1 a₁), b'), ?_⟩
        change (negA 0 (dA 0 (addA 1 a₂ (negA 1 a₁))),
                addB 1 (f 1 (addA 1 a₂ (negA 1 a₁))) (dB 1 b')) = (a, b)
        apply Prod.ext
        · rw [hA.2.1 0 a₂ (negA 1 a₁), ha₂, (hA.1 0).2.2.1,
              ab_hom_neg (hA.1 1) (hA.1 0) (hA.2.1 0) a₁,
              ab_neg_neg (addA 0) (negA 0) (zeroA 0) (hA.1 0), ← ha₁]
        · have h1 := (ab_sub_eq_iff (addB 1) (negB 1) (zeroB 1) (hB.1 1)
            (addB 1 b (f 1 a₁)) (f 1 a₂) (dB 1 b')).mp hb'
          rw [hf.1 1 a₂ (negA 1 a₁), ab_hom_neg (hA.1 1) (hB.1 1) (hf.1 1) a₁]
          calc
            addB 1 (addB 1 (f 1 a₂) (negB 1 (f 1 a₁))) (dB 1 b')
                = addB 1 (addB 1 (f 1 a₂) (dB 1 b')) (negB 1 (f 1 a₁)) := by
                  rw [(hB.1 1).1, (hB.1 1).2.1 (negB 1 (f 1 a₁)) (dB 1 b'), ← (hB.1 1).1]
            _ = addB 1 (addB 1 b (f 1 a₁)) (negB 1 (f 1 a₁)) := by rw [← h1]
            _ = b := by
                  rw [(hB.1 1).1, ab_add_neg (addB 1) (negB 1) (zeroB 1) (hB.1 1),
                      ab_add_zero (addB 1) (negB 1) (zeroB 1) (hB.1 1)]
      | succ k =>
        rcases x with ⟨a, b⟩
        change (negA k (dA k a), addB (k + 1) (f (k + 1) a) (dB (k + 1) b)) = (zeroA k, zeroB (k + 1)) at hx
        have hda : dA k a = zeroA k :=
          ab_eq_zero_of_neg_zero (addA k) (negA k) (zeroA k) (hA.1 k) (congrArg Prod.fst hx)
        have hsum : addB (k + 1) (f (k + 1) a) (dB (k + 1) b) = zeroB (k + 1) := congrArg Prod.snd hx
        have hfb : f (k + 1) a = dB (k + 1) (negB (k + 2) b) := by
          rw [ab_hom_neg (hB.1 (k + 2)) (hB.1 (k + 1)) (hB.2.1 (k + 1)) b]
          exact ab_eq_neg_of_add_zero (addB (k + 1)) (negB (k + 1)) (zeroB (k + 1)) (hB.1 (k + 1)) hsum
        rcases hinjS k a hda ⟨negB (k + 2) b, hfb⟩ with ⟨a₁, ha₁⟩
        have hdb1 : dB (k + 1) (addB (k + 2) b (f (k + 2) a₁)) = zeroB (k + 1) := by
          rw [hB.2.1 (k + 1) b (f (k + 2) a₁), ← hf.2 (k + 1) a₁, ← ha₁, (hB.1 (k + 1)).2.1, hsum]
        rcases hsurjS (k + 1) (addB (k + 2) b (f (k + 2) a₁)) hdb1 with ⟨a₂, b', ha₂, hb'⟩
        refine ⟨(addA (k + 2) a₂ (negA (k + 2) a₁), b'), ?_⟩
        change (negA (k + 1) (dA (k + 1) (addA (k + 2) a₂ (negA (k + 2) a₁))),
                addB (k + 2) (f (k + 2) (addA (k + 2) a₂ (negA (k + 2) a₁))) (dB (k + 2) b')) = (a, b)
        apply Prod.ext
        · rw [hA.2.1 (k + 1) a₂ (negA (k + 2) a₁), ha₂, (hA.1 (k + 1)).2.2.1,
              ab_hom_neg (hA.1 (k + 2)) (hA.1 (k + 1)) (hA.2.1 (k + 1)) a₁,
              ab_neg_neg (addA (k + 1)) (negA (k + 1)) (zeroA (k + 1)) (hA.1 (k + 1)), ← ha₁]
        · have h1 := (ab_sub_eq_iff (addB (k + 2)) (negB (k + 2)) (zeroB (k + 2)) (hB.1 (k + 2))
            (addB (k + 2) b (f (k + 2) a₁)) (f (k + 2) a₂) (dB (k + 2) b')).mp hb'
          rw [hf.1 (k + 2) a₂ (negA (k + 2) a₁), ab_hom_neg (hA.1 (k + 2)) (hB.1 (k + 2)) (hf.1 (k + 2)) a₁]
          calc
            addB (k + 2) (addB (k + 2) (f (k + 2) a₂) (negB (k + 2) (f (k + 2) a₁))) (dB (k + 2) b')
                = addB (k + 2) (addB (k + 2) (f (k + 2) a₂) (dB (k + 2) b')) (negB (k + 2) (f (k + 2) a₁)) := by
                  rw [(hB.1 (k + 2)).1, (hB.1 (k + 2)).2.1 (negB (k + 2) (f (k + 2) a₁)) (dB (k + 2) b'), ← (hB.1 (k + 2)).1]
            _ = addB (k + 2) (addB (k + 2) b (f (k + 2) a₁)) (negB (k + 2) (f (k + 2) a₁)) := by rw [← h1]
            _ = b := by
                  rw [(hB.1 (k + 2)).1, ab_add_neg (addB (k + 2)) (negB (k + 2)) (zeroB (k + 2)) (hB.1 (k + 2)),
                      ab_add_zero (addB (k + 2)) (negB (k + 2)) (zeroB (k + 2)) (hB.1 (k + 2))]
  · rintro ⟨hacyc0, hacycS⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ⟨b, hfb⟩
      have hcyc : coneDiff addB negA dA dB f 0 (a, negB 1 b) = coneZero zeroA zeroB 0 := by
        change addB 0 (f 0 a) (dB 0 (negB 1 b)) = zeroB 0
        rw [ab_hom_neg (hB.1 1) (hB.1 0) (hB.2.1 0) b, hfb]
        exact ab_add_neg (addB 0) (negB 0) (zeroB 0) (hB.1 0) _
      rcases hacycS 0 (a, negB 1 b) hcyc with ⟨⟨a', b'⟩, hpre⟩
      refine ⟨negA 1 a', ?_⟩
      have hf1 : negA 0 (dA 0 a') = a := congrArg Prod.fst hpre
      rw [ab_hom_neg (hA.1 1) (hA.1 0) (hA.2.1 0) a', hf1]
    · intro n a hda ⟨b, hfb⟩
      have hcyc : coneDiff addB negA dA dB f (n + 1) (a, negB (n + 2) b) = coneZero zeroA zeroB (n + 1) := by
        change (negA n (dA n a), addB (n + 1) (f (n + 1) a) (dB (n + 1) (negB (n + 2) b))) =
          (zeroA n, zeroB (n + 1))
        apply Prod.ext
        · rw [hda, ab_neg_zero (addA n) (negA n) (zeroA n) (hA.1 n)]
        · rw [ab_hom_neg (hB.1 (n + 2)) (hB.1 (n + 1)) (hB.2.1 (n + 1)) b, hfb]
          exact ab_add_neg (addB (n + 1)) (negB (n + 1)) (zeroB (n + 1)) (hB.1 (n + 1)) _
      rcases hacycS (n + 1) (a, negB (n + 2) b) hcyc with ⟨⟨a', b'⟩, hpre⟩
      refine ⟨negA (n + 2) a', ?_⟩
      have hf1 : negA (n + 1) (dA (n + 1) a') = a := congrArg Prod.fst hpre
      rw [ab_hom_neg (hA.1 (n + 2)) (hA.1 (n + 1)) (hA.2.1 (n + 1)) a', hf1]
    · intro b
      rcases hacyc0 b with ⟨⟨a, b'⟩, hpre⟩
      refine ⟨a, b', ?_⟩
      change addB 0 (f 0 a) (dB 0 b') = b at hpre
      exact (ab_sub_eq_iff (addB 0) (negB 0) (zeroB 0) (hB.1 0) b (f 0 a) (dB 0 b')).mpr hpre.symm
    · intro n b hdb
      cases n with
      | zero =>
        have hcyc : coneDiff addB negA dA dB f 0 (zeroA 0, b) = coneZero zeroA zeroB 0 := by
          change addB 0 (f 0 (zeroA 0)) (dB 0 b) = zeroB 0
          rw [ab_hom_zero (hA.1 0) (hB.1 0) (hf.1 0), hdb, (hB.1 0).2.2.1]
        rcases hacycS 0 (zeroA 0, b) hcyc with ⟨⟨a', b'⟩, hpre⟩
        refine ⟨a', b', ?_, ?_⟩
        · exact ab_eq_zero_of_neg_zero (addA 0) (negA 0) (zeroA 0) (hA.1 0) (congrArg Prod.fst hpre)
        · have hsnd : addB 1 (f 1 a') (dB 1 b') = b := congrArg Prod.snd hpre
          exact (ab_sub_eq_iff (addB 1) (negB 1) (zeroB 1) (hB.1 1) b (f 1 a') (dB 1 b')).mpr hsnd.symm
      | succ k =>
        have hcyc : coneDiff addB negA dA dB f (k + 1) (zeroA (k + 1), b) = coneZero zeroA zeroB (k + 1) := by
          change (negA k (dA k (zeroA (k + 1))), addB (k + 1) (f (k + 1) (zeroA (k + 1))) (dB (k + 1) b)) =
            (zeroA k, zeroB (k + 1))
          apply Prod.ext
          · rw [ab_hom_zero (hA.1 (k + 1)) (hA.1 k) (hA.2.1 k), ab_neg_zero (addA k) (negA k) (zeroA k) (hA.1 k)]
          · rw [ab_hom_zero (hA.1 (k + 1)) (hB.1 (k + 1)) (hf.1 (k + 1)), hdb, (hB.1 (k + 1)).2.2.1]
        rcases hacycS (k + 1) (zeroA (k + 1), b) hcyc with ⟨⟨a', b'⟩, hpre⟩
        refine ⟨a', b', ?_, ?_⟩
        · exact ab_eq_zero_of_neg_zero (addA (k + 1)) (negA (k + 1)) (zeroA (k + 1)) (hA.1 (k + 1))
            (congrArg Prod.fst hpre)
        · have hsnd : addB (k + 2) (f (k + 2) a') (dB (k + 2) b') = b := congrArg Prod.snd hpre
          exact (ab_sub_eq_iff (addB (k + 2)) (negB (k + 2)) (zeroB (k + 2)) (hB.1 (k + 2))
            b (f (k + 2) a') (dB (k + 2) b')).mpr hsnd.symm

end Part4

end OMA.P_mo_331413

theorem OMA.solution : type_of% @OMA.S_mo_331413.main :=
  ⟨⟨fun add neg zero dh dv hA hdh hdv hdh2 hdv2 hanti =>
      OMA.P_mo_331413.part1_tot add neg zero dh dv hA hdh hdv hdh2 hdv2 hanti,
    fun C add neg zero dh dv hC hdh hcomm p q x =>
      OMA.P_mo_331413.part1_koszul C add neg zero dh dv hC hdh hcomm p q x,
    fun tadd tneg tzero actR actL dR dN dM degN degR tens hT hbal hLeibN hLeibM hdeg n r m =>
      OMA.P_mo_331413.part1_leibniz tadd tneg tzero actR actL dR dN dM degN degR tens hT hbal hLeibN hLeibM hdeg n r m⟩,
   OMA.P_mo_331413.part2_proof,
   OMA.P_mo_331413.part3_proof,
   ⟨fun A B addA negA zeroA dA addB negB zeroB dB f g s hA hB hht hs =>
      OMA.P_mo_331413.part4_homotopy A B addA negA zeroA dA addB negB zeroB dB f g s hA hB hht hs,
    fun A B addA negA zeroA dA addB negB zeroB dB f hA hB hf =>
      ⟨OMA.P_mo_331413.part4_cone_sq A B addA negA zeroA dA addB negB zeroB dB f hA hB hf,
       OMA.P_mo_331413.part4_cone_qis A B addA negA zeroA dA addB negB zeroB dB f hA hB hf⟩⟩⟩
