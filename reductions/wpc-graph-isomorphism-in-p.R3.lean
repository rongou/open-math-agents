import OMAStatements.S_wpc_graph_isomorphism_in_p
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Graph isomorphism via abstract isometry of almost Hamming cubes

Author: Ethan (@Ethant35)

A binary matrix maps x to xM, with coefficients in the two-element field.
Distances between messages x,y are the Hamming weights of (x-y)M.
The decision problem allows arbitrary isometries, without linearity, a
specified base point, or an action on codeword coordinates.

Given an n-vertex graph, put R private coordinates at each vertex and
two coordinates at each ordered pair. Split nonedges over two private
positions and use the parity of the endpoints for edges. The resulting
weight satisfies

  w(x) + 4 times the number of induced edges = (R+2n) times the support size.

For R > 2n+3 the shell of weight R+2n consists exactly of the vertex vectors.
The distances within this shell recover adjacency. The promised distortion
relative to R times Hamming distance is at most 1 + 2n/R. The exponent
controlling the approximation can be chosen by the decision algorithm.
See also Petrank and Roth, Is code equivalence easy to decide? (1997),
for the classical graph-to-code reduction under coordinate permutations.

The open parts are a uniform bit-matrix transformation and a polynomial-time
gap test on the stated promise. An arbitrary map which changes distances
of at most two row weights by at most three already suffices to recover
adjacency, even without assuming injectivity or linearity.
The argument below includes the code geometry, the correspondence in both directions and TM2 composition.
-/

namespace OMA.R_wpc_graph_isomorphism_in_p_R3

open OMA.S_wpc_graph_isomorphism_in_p
open SimpleGraph Turing StateTransition Finset

/-- Matrix expansion on all square binary inputs. Each new bit is a
copy, a constant or a complemented input bit, with fixed index tests. -/
def H1 : Prop :=
  let Rect := Σ n : ℕ, Σ m : ℕ, Fin n → Fin m → Bool
  let pack (M : Rect) :=
    delimit (Computability.encodeNat M.1) ++ delimit (Computability.encodeNat M.2.1) ++
      (List.finRange M.1).flatMap (fun i => (List.finRange M.2.1).map (M.2.2 i))
  let pair (p : Rect × Rect) := delimit (pack p.1) ++ pack p.2
  let square (n : ℕ) (A : Fin n → Fin n → Bool) :=
    delimit (Computability.encodeNat n) ++
      (List.finRange n).flatMap (fun i => (List.finRange n).map (A i))
  let build (n r : ℕ) (A : Fin n → Fin n → Bool) :=
    let ix : Fin (n*r+n*n*2) ≃ ((Fin n × Fin r) ⊕ ((Fin n × Fin n) × Bool)) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
        (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finTwoEquiv)))
    fun (i : Fin n) (j : Fin (n*r+n*n*2)) =>
      Sum.elim (fun p => decide (i = p.1))
        (fun p =>
          if p.2 then !(A p.1.1 p.1.2) && decide (i = p.1.2)
          else xor (decide (i = p.1.1)) (A p.1.1 p.1.2 && decide (i = p.1.2)))
        (ix j)
  let expand (d n : ℕ) (A : Fin n → Fin n → Bool) : Rect :=
    let r := 2*(n+1)^d + 5
    ⟨n,n*r+n*n*2,build n r A⟩
  ∀ d : ℕ, ∃ (T : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ (n k : ℕ) (A : Fin n → Fin n → Bool) (B : Fin k → Fin k → Bool),
      let input := delimit (square n A) ++ square k B
      let output := pair (expand d n A, expand d k B)
      Nonempty (TM2OutputsInTime T.tm (input.map T.inputAlphabet.invFun)
        (some (output.map T.outputAlphabet.invFun)) (p.eval input.length))

/-- Distinguish exact isometry from the absence of even a local approximate map. Each generator
column has at most two ones. Distances differ from scaled Hamming distance
by at most a prescribed small relative error. Every row has the same
weight. Accept all isometric pairs. An accepted pair must have the same
dimension and there must be a map preserving distances up to two row weights
with additive error at most three. This map need not be injective.
No prescribed answer is needed between these two cases. -/
def H2 : Prop :=
  let Rect := Σ n : ℕ, Σ m : ℕ, Fin n → Fin m → Bool
  let pack (M : Rect) :=
    delimit (Computability.encodeNat M.1) ++ delimit (Computability.encodeNat M.2.1) ++
      (List.finRange M.1).flatMap (fun i => (List.finRange M.2.1).map (M.2.2 i))
  let pair (p : Rect × Rect) := delimit (pack p.1) ++ pack p.2
  let weight (n m : ℕ) (M : Fin n → Fin m → Bool) (x : Fin n → ZMod 2) :=
    ∑ j, (∑ i, if M i j then x i else 0).val
  let good (d n m : ℕ) (M : Fin n → Fin m → Bool) :=
    let r := 2*(n+1)^d + 5
    (∀ j, (univ.filter fun i => M i j = true).card ≤ 2) ∧
    (∀ x : Fin n → ZMod 2, r * (∑ i, (x i : ZMod 2).val) ≤ weight n m M x ∧
      weight n m M x ≤ (r+2*n) * (∑ i, (x i).val)) ∧
    ∀ i : Fin n, weight n m M (fun j => if j = i then 1 else 0) = r+2*n
  let iso (n m k l : ℕ) (M : Fin n → Fin m → Bool) (N : Fin k → Fin l → Bool) :=
    ∃ e : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2),
      ∀ x y, weight n m M (x-y) = weight k l N (e x-e y)
  let localMap (d n m k l : ℕ) (M : Fin n → Fin m → Bool) (N : Fin k → Fin l → Bool) :=
    let W := 2*(n+1)^d + 5 + 2*n
    n = k ∧ ∃ f : (Fin n → ZMod 2) → (Fin k → ZMod 2),
      ∀ x y, weight n m M (x-y) ≤ 2*W →
        weight n m M (x-y) ≤ weight k l N (f x-f y) + 3 ∧
        weight k l N (f x-f y) ≤ weight n m M (x-y) + 3
  ∃ d : ℕ, 2 ≤ d ∧ ∃ f : Rect × Rect → Bool,
    Nonempty (TM2ComputableInPolyTime pair encodeBool f) ∧
    ∀ (n m k l : ℕ) (M : Fin n → Fin m → Bool) (N : Fin k → Fin l → Bool),
      good d n m M → good d k l N →
        (iso n m k l M N → f (⟨n,m,M⟩,⟨k,l,N⟩) = true) ∧
        (f (⟨n,m,M⟩,⟨k,l,N⟩) = true → localMap d n m k l M N)

/-! ## The weight formula for the generator -/

variable {n k m l r : ℕ}

lemma binary_pair (b : Bool) (x y : ZMod 2) :
    (if b then 0 else y).val + (if b then x+y else x).val +
      2 * (if b then x.val*y.val else 0) = x.val + y.val := by
  revert b x y
  decide +kernel

lemma weight_pair (A : Fin n → Fin n → Bool) (ha : ∀ i, A i i = false)
    (x : Fin n → ZMod 2) (u v : Fin n) :
    (∑ t : Bool, (∑ i, if (if t then !(A u v) && decide (i = v)
        else xor (decide (i = u)) (A u v && decide (i = v))) then x i else 0).val)
        + 2 * (if A u v then (x u).val*(x v).val else 0) =
      (x u).val + (x v).val := by
  have id0 : (∑ i, if !(A u v) && decide (i = v) then x i else 0) =
      if A u v then 0 else x v := by
    cases A u v <;> simp
  have id1 : (∑ i, if xor (decide (i = u)) (A u v && decide (i = v))
        then x i else 0) = if A u v then x u+x v else x u := by
    cases h : A u v with
    | false => simp
    | true =>
      have huv : u ≠ v := by intro he; subst v; simp [ha] at h
      have ht (i : Fin n) :
          (if xor (decide (i = u)) (true && decide (i = v)) then x i else 0) =
          (if i=u then x i else 0) + (if i=v then x i else 0) := by
        by_cases hu : i = u
        · subst i; simp [huv]
        by_cases hv : i = v <;> simp [hu,hv,Ne.symm huv]
      simp_rw [ht,sum_add_distrib]
      simp
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, if_false, id0, id1]
  exact binary_pair _ _ _

lemma sparse_weight (n r : ℕ) (A : Fin n → Fin n → Bool) (ha : ∀ i, A i i = false) :
  let build (n r : ℕ) (A : Fin n → Fin n → Bool) :=
    let ix : Fin (n*r+n*n*2) ≃ ((Fin n × Fin r) ⊕ ((Fin n × Fin n) × Bool)) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
        (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finTwoEquiv)))
    fun (i : Fin n) (j : Fin (n*r+n*n*2)) =>
      Sum.elim (fun p => decide (i = p.1))
        (fun p =>
          if p.2 then !(A p.1.1 p.1.2) && decide (i = p.1.2)
          else xor (decide (i = p.1.1)) (A p.1.1 p.1.2 && decide (i = p.1.2)))
        (ix j)
  let weight (n m : ℕ) (M : Fin n → Fin m → Bool) (x : Fin n → ZMod 2) :=
    ∑ j, (∑ i, if M i j then x i else 0).val
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  let M := build n r A
  (∀ j, (univ.filter fun i => M i j = true).card ≤ 2) ∧ law n r A (weight n _ M) := by
  intro build weight law M
  let ix : Fin (n*r+n*n*2) ≃ ((Fin n × Fin r) ⊕ ((Fin n × Fin n) × Bool)) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finTwoEquiv)))
  let col (i : Fin n) (j : (Fin n × Fin r) ⊕ ((Fin n × Fin n) × Bool)) :=
    Sum.elim (fun p => decide (i=p.1)) (fun p =>
      if p.2 then !(A p.1.1 p.1.2) && decide (i = p.1.2)
      else xor (decide (i = p.1.1)) (A p.1.1 p.1.2 && decide (i = p.1.2))) j
  constructor
  · intro j
    change (univ.filter fun i => col i (ix j) = true).card ≤ 2
    rcases ix j with ⟨u,t⟩ | ⟨⟨u,v⟩,t⟩
    · apply le_trans _ (Finset.card_le_two (a := u) (b := u))
      refine card_le_card fun i hi => ?_
      simpa [col] using hi
    · apply le_trans _ (Finset.card_le_two (a := u) (b := v))
      refine card_le_card fun i hi => ?_
      by_contra h
      simp at h
      simp [col,h.1,h.2] at hi
  intro x
  let z := ∑ i, (x i).val
  let P := fun u v => ∑ t : Bool, (∑ i, if col i (.inr ((u,v),t)) then x i else 0).val
  have form : weight n _ M x = r*z + ∑ u, ∑ v, P u v := by
    change (∑ j, (∑ i, if col i (ix j) then x i else 0).val) = _
    rw [ix.sum_comp (fun j => (∑ i, if col i j then x i else 0).val),
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have left : (∑ u : Fin n, ∑ t : Fin r, (∑ i, if col i (.inl (u,t)) then x i else 0).val) =
        r*z := by simp [col,z,mul_sum]
    rw [left, Fintype.sum_prod_type]
  have pairs (u v) : P u v + 2 * (if A u v then (x u).val*(x v).val else 0) =
      (x u).val + (x v).val := weight_pair A ha x u v
  rw [form]
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [add_assoc]
  have both : (∑ u, ∑ v, P u v) +
      2 * (∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) = 2*n*z := by
    simp only [mul_sum,←sum_add_distrib,pairs]
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
    unfold z
    ring
  rw [both,add_mul]

lemma val_one_two : (1:ZMod 2).val = 1 := by decide +kernel

lemma unit_coords (i : Fin n) :
    (∑ j : Fin n, (if j=i then (1:ZMod 2) else 0).val) = 1 := by
  simp [apply_ite ZMod.val,val_one_two]

lemma vertex_weight (A : Fin n → Fin n → Bool)
    (w : (Fin n → ZMod 2) → ℕ) (r : ℕ) (ha : ∀ i, A i i = false) :
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  law n r A w → ∀ i : Fin n, w (fun j => if j=i then 1 else 0) = r+2*n := by
  intro law hw i
  have eq := (hw (fun j => if j=i then 1 else 0)).2
  rw [unit_coords, mul_one] at eq
  have hp :
      (∑ j : Fin n, ∑ k : Fin n,
        if A j k then (if j=i then (1:ZMod 2) else 0).val *
          (if k=i then (1:ZMod 2) else 0).val else 0) = 0 := by
    refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj,hk,ha]
  rw [hp] at eq
  simpa using eq

lemma pair_coords (i j : Fin n) (hne : i ≠ j) :
    let u := fun (a b : Fin n) => if b=a then (1:ZMod 2) else 0
    ∀ f : Fin n → ℕ, (∑ k, ((u i-u j) k).val * f k) = f i + f j := by
  intro u f
  have hi (k) : ((u i-u j) k).val * f k =
      (if k=i then f k else 0) + (if k=j then f k else 0) := by
    by_cases h1 : k=i
    · subst k
      simp [u,hne,val_one_two]
    by_cases h2 : k=j
    · subst k
      simp [u,Ne.symm hne,CharTwo.neg_eq,val_one_two]
    simp [u,h1,h2]
  simp_rw [hi,sum_add_distrib]
  simp

lemma pair_shell (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ)
    (r : ℕ) (ha : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i) :
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  let u := fun (a b : Fin n) => if b=a then (1:ZMod 2) else 0
  law n r A w → ∀ i j : Fin n, i ≠ j →
    w (u i-u j) + (if A i j then 4 else 0) = 2*(r+2*n) := by
  intro law u hw i j hne
  let x := u i-u j
  have pairs (f : Fin n → ℕ) : (∑ k, (x k).val * f k) = f i + f j := pair_coords i j hne f
  have hc : (∑ k, (x k).val) = 2 := by simpa using pairs (fun _ => 1)
  have hp : (∑ a, ∑ b, if A a b then (x a).val*(x b).val else 0) =
      if A i j then 2 else 0 := by
    have row (a : Fin n) :
        (∑ b, if A a b then (x a).val*(x b).val else 0) =
          (x a).val * ((if A a i then 1 else 0) + (if A a j then 1 else 0)) := by
      rw [← pairs (fun b => if A a b then 1 else 0),mul_sum]
      refine sum_congr rfl fun b _ => ?_
      cases A a b <;> simp
    simp_rw [row]
    rw [pairs (fun a => (if A a i then 1 else 0) + (if A a j then 1 else 0))]
    simp [ha,hs j i]
    split <;> rfl
  have he := (hw x).2
  rw [hc,hp] at he
  change w x + _ = _
  cases hb : A i j <;> simp [hb] at he ⊢ <;> omega

lemma weight_gap (A : Fin n → Fin n → Bool)
    (w : (Fin n → ZMod 2) → ℕ) (r : ℕ) (hr : 2*n+3 < r) :
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  law n r A w → ∀ x : Fin n → ZMod 2, r+2*n ≤ w x+3 → w x ≤ r+2*n+3 →
    ∃ i : Fin n, x = fun j => if j=i then 1 else 0 := by
  intro law hw x lower upper
  obtain ⟨lo,eq⟩ := hw x
  have hc : (∑ i, (x i).val) = 1 := by
    by_contra he
    rcases lt_or_gt_of_ne he with hh|hh
    · rw [show (∑ i, (x i).val) = 0 by omega, mul_zero] at eq
      omega
    · have : r * 2 ≤ w x := (Nat.mul_le_mul_left r hh).trans lo
      omega
  have hv (i) : (x i).val = if x i = 1 then 1 else 0 := by
    generalize x i = t
    revert t
    decide +kernel
  simp_rw [hv,sum_boole] at hc
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨i,?_⟩
  funext j
  have h1 : x j = 1 ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun k => x k = 1) ↔ j ∈ ({i} : Finset (Fin n)) by rw [hi])
  simp only [← h1]
  generalize x j = t
  revert t
  decide +kernel

lemma forward_code (A : Fin n → Fin n → Bool) (B : Fin k → Fin k → Bool)
    (w : (Fin n → ZMod 2) → ℕ) (z : (Fin k → ZMod 2) → ℕ) (r : ℕ) :
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  law n r A w → law k r B z → ∀ e : Fin n ≃ Fin k, (∀ i j, A i j = B (e i) (e j)) →
    ∃ f : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2), ∀ x y, w (x-y) = z (f x-f y) := by
  intro law hw hz e he
  have hcard : n = k := by simpa using Fintype.card_congr e
  let f := e.arrowCongr (Equiv.refl (ZMod 2))
  refine ⟨f, fun x y => ?_⟩
  have hxy (i : Fin n) : (f x - f y) (e i) = (x-y) i := by simp [f]
  have ht : (∑ i, ((x-y) i).val) = ∑ k, ((f x-f y) k).val :=
    Fintype.sum_equiv e _ _ (fun i => by rw [hxy])
  have hj : (∑ i, ∑ j, if A i j then ((x-y) i).val*((x-y) j).val else 0) =
      ∑ i, ∑ j, if B i j then ((f x-f y) i).val*((f x-f y) j).val else 0 := by
    exact Fintype.sum_equiv e _ _ (fun i => Fintype.sum_equiv e _ _
      (fun j => by rw [hxy,hxy,he]))
  have h := (hw (x-y)).2
  rw [hj,ht,show r+2*n=r+2*k by omega] at h
  exact Nat.add_right_cancel (h.trans (hz (f x-f y)).2.symm)

lemma recover_graph (A B : Fin n → Fin n → Bool)
    (w z : (Fin n → ZMod 2) → ℕ) (r : ℕ) (hr : 2*n+3 < r)
    (ha : ∀ i, A i i = false) (hb : ∀ i, B i i = false)
    (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i) :
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  law n r A w → law n r B z →
    (∃ f : (Fin n → ZMod 2) → (Fin n → ZMod 2), ∀ x y, w (x-y) ≤ 2*(r+2*n) →
      w (x-y) ≤ z (f x-f y)+3 ∧ z (f x-f y) ≤ w (x-y)+3) →
      ∃ e : Equiv.Perm (Fin n), ∀ i j, A i j = B (e i) (e j) := by
  rintro law hw hz ⟨f,hf⟩
  let u := fun (i j : Fin n) => if j=i then (1:ZMod 2) else 0
  have lift (i : Fin n) : ∃ j : Fin n, f (u i)-f 0 = u j := by
    have hi : w (u i) = r+2*n := vertex_weight A w r ha hw i
    have ht := hf (u i) 0 (by rw [sub_zero,hi]; omega)
    rw [sub_zero,hi] at ht
    exact weight_gap B z r hr hz _ ht.1 ht.2
  choose p hp using lift
  have hin : Function.Injective p := by
    intro i j hij
    by_contra hn
    have wa : w (u i-u j) + (if A i j then 4 else 0) = 2*(r+2*n) :=
      pair_shell A w r ha sa hw i j hn
    have he := (hf (u i) (u j) (by omega)).1
    rw [← sub_sub_sub_cancel_right (f (u i)) (f (u j)) (f 0), hp,hp,hij,sub_self] at he
    have hz0 := (hz 0).2
    simp at hz0
    split at wa <;> omega
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hin)
  refine ⟨e, fun i j => ?_⟩
  change A i j = B (p i) (p j)
  by_cases h : i = j
  · rw [h,ha,hb]
  have wa : w (u i-u j) + (if A i j then 4 else 0) = 2*(r+2*n) :=
    pair_shell A w r ha sa hw i j h
  have wb : z (u (p i)-u (p j)) + (if B (p i) (p j) then 4 else 0) = 2*(r+2*n) :=
    pair_shell B z r hb sb hz _ _ (hin.ne h)
  have pe := hf (u i) (u j) (by omega)
  rw [← sub_sub_sub_cancel_right (f (u i)) (f (u j)) (f 0), hp,hp] at pe
  cases hA : A i j <;> cases hB : B (p i) (p j) <;> simp [hA,hB] at wa wb ⊢ <;> omega

lemma abstract_iso (d : ℕ) (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (A : Fin n → Fin n → Bool) (B : Fin k → Fin k → Bool)
    (ha : ∀ i j, A i j = true ↔ G.Adj i j) (hb : ∀ i j, B i j = true ↔ H.Adj i j)
    (w : (Fin n → ZMod 2) → ℕ) (z : (Fin k → ZMod 2) → ℕ) :
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  law n (2*(n+1)^d+5) A w → law k (2*(k+1)^d+5) B z →
    ∀ b : Bool,
      ((∃ f : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2), ∀ x y, w (x-y) = z (f x-f y)) →
        b = true) →
      (b = true → n = k ∧ ∃ f : (Fin n → ZMod 2) → (Fin k → ZMod 2),
        ∀ x y, w (x-y) ≤ 2*(2*(n+1)^d+5+2*n) →
          w (x-y) ≤ z (f x-f y)+3 ∧ z (f x-f y) ≤ w (x-y)+3) →
      (b = true ↔ Nonempty (G ≃g H)) := by
  intro law hw hz b yes approx
  constructor
  · intro ht
    obtain ⟨eq,f,hf⟩ := approx ht
    subst k
    have hr : 2*n+3 < 2*(n+1)^d+5 := by have := Nat.le_self_pow (by omega : d ≠ 0) (n+1); omega
    obtain ⟨e,he⟩ := recover_graph A B w z _ hr
      (by intro i; simpa [← Bool.not_eq_true] using mt (ha i i).mp (G.loopless.irrefl i))
      (by intro i; simpa [← Bool.not_eq_true] using mt (hb i i).mp (H.loopless.irrefl i))
      (fun i j => Bool.eq_iff_iff.mpr ((ha i j).trans ((G.adj_comm i j).trans (ha j i).symm)))
      (fun i j => Bool.eq_iff_iff.mpr ((hb i j).trans ((H.adj_comm i j).trans (hb j i).symm)))
      hw hz ⟨f,hf⟩
    exact ⟨⟨e,fun {i j} => (hb _ _).symm.trans (by rw [← he]; exact ha i j)⟩⟩
  · rintro ⟨e⟩
    apply yes
    have hcard : n = k := by simpa using Fintype.card_congr e.toEquiv
    subst k
    exact forward_code A B w z _ hw hz e.toEquiv fun i j =>
      Bool.eq_iff_iff.mpr ((ha i j).trans (e.map_rel_iff.symm.trans (hb _ _).symm))

-- TM2 composition from Ethan's R2 submission, PR #262551.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7c38286035919051ee5ddbef9b0fc5abfdfc853/reductions/wpc-graph-isomorphism-in-p.R2.lean#L664-L1059
/-! ## Composition of deterministic stack machines

Translate a stack program into a larger machine by injecting its stack
indices, changing alphabets by equivalences, and relabeling its states.
Translating halt as a jump starts the second program. Only the output
stack of the first program is shared with the second program. -/

lemma packed_stacks {K I : Type} [DecidableEq K] [DecidableEq I] {A : K → Type} {B : I → Type}
    (i : K → I) (hi : Function.Injective i) (e : ∀ k, A k ≃ B (i k)) :
    ∃ P : (∀ k, List (A k)) → (∀ j, List (B j)),
      (∀ s k, P s (i k) = (s k).map (e k)) ∧
      (∀ s j, (∀ k, i k ≠ j) → P s j = []) ∧
      ∀ s k xs, P (Function.update s k xs) = Function.update (P s) (i k) (xs.map (e k)) := by
  classical
  let P := fun (s : ∀ k, List (A k)) (j : I) =>
    if h : ∃ k, i k = j then
      (h.choose_spec ▸ (s h.choose).map (e h.choose) : List (B j))
    else []
  have hit (s : ∀ k, List (A k)) (k : K) : P s (i k) = (s k).map (e k) := by
    have aux (u : K) (hu : i u = i k) : (hu ▸ (s u).map (e u) : List (B (i k))) = (s k).map (e k) := by
      obtain rfl := hi hu
      rfl
    have h : ∃ u, i u = i k := ⟨k,rfl⟩
    unfold P
    rw [dif_pos h]
    exact aux _ h.choose_spec
  have miss (s : ∀ k, List (A k)) (j : I) (h : ∀ k, i k ≠ j) : P s j = [] := by
    unfold P
    rw [dif_neg (not_exists.mpr h)]
  refine ⟨P,hit,miss,?_⟩
  intro s k xs
  funext j
  by_cases hj : ∃ u, i u = j
  · obtain ⟨u,rfl⟩ := hj
    by_cases h : u = k
    · subst u
      rw [hit,Function.update_self,Function.update_self]
    · rw [hit,Function.update_of_ne h,Function.update_of_ne (hi.ne h),hit]
  · have h := not_exists.mp hj
    rw [miss _ j h,Function.update_of_ne (Ne.symm (h k)),miss _ j h]

lemma translate_stmt (M : FinTM2) {I L S : Type} [DecidableEq I] {B : I → Type}
    (i : M.K → I) (e : ∀ k, M.Γ k ≃ B (i k))
    (label : M.Λ → L) (exit : Option L)
    (put : M.σ → S) (get : S → M.σ) (read : ∀ x, get (put x) = x)
    (P : (∀ k, List (M.Γ k)) → (∀ j, List (B j)))
    (hit : ∀ s k, P s (i k) = (s k).map (e k))
    (update : ∀ s k xs, P (Function.update s k xs) = Function.update (P s) (i k) (xs.map (e k)))
    (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∃ u : TM2.Stmt B L S, ∀ x s,
      TM2.stepAux u (put x) (P s) =
        let t := TM2.stepAux q x s
        (⟨t.l.elim exit (fun a => some (label a)),put t.var,P t.stk⟩ : TM2.Cfg B L S) := by
  have getHead (k : M.K) (xs : List (M.Γ k)) :
      ((xs.map (e k)).head?).map (e k).symm = xs.head? := by
    cases xs <;> simp
  have getTail (k : M.K) (xs : List (M.Γ k)) :
      (xs.map (e k)).tail = xs.tail.map (e k) := by
    cases xs <;> rfl
  induction q with
  | halt =>
    cases exit with
    | none => exact ⟨.halt, fun _ _ => rfl⟩
    | some l => exact ⟨.goto (fun _ => l), fun _ _ => rfl⟩
  | goto f =>
    refine ⟨.goto (fun x => label (f (get x))),?_⟩
    intro x s
    simp only [TM2.stepAux,read]
    rfl
  | push k f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.push (i k) (fun x => e k (f (get x))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read,hit]
    simpa only [update,List.map_cons] using hu x (Function.update s k (f x :: s k))
  | pop k f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.pop (i k) (fun x z => put (f (get x) (z.map (e k).symm))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read,hit,getHead,getTail]
    simpa only [update] using hu (f x (s k).head?) (Function.update s k (s k).tail)
  | peek k f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.peek (i k) (fun x z => put (f (get x) (z.map (e k).symm))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read,hit,getHead]
    exact hu _ _
  | load f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.load (fun x => put (f (get x))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read]
    exact hu _ _
  | branch f q r l h =>
    obtain ⟨u,hu⟩ := l
    obtain ⟨v,hv⟩ := h
    refine ⟨.branch (fun x => f (get x)) u v,?_⟩
    intro x s
    simp only [TM2.stepAux,read]
    cases f x
    · exact hv x s
    · exact hu x s

/-- For a successful finite run it is enough to simulate the actual steps.
This permits a new machine to continue when the old machine halts. -/
lemma simulate_success {X Y : Type} (f : X → Option X) (g : Y → Option Y) (F : X → Y)
    (step : ∀ a b, f a = some b → g (F a) = some (F b)) (a b : X) (t : ℕ)
    (run : (flip bind f)^[t] (some a) = some b) :
    (flip bind g)^[t] (some (F a)) = some (F b) := by
  induction t generalizing a with
  | zero =>
    have h : a = b := Option.some.inj run
    rw [h]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (flip bind f)^[t] (f a) = some b at run
    change (flip bind g)^[t] (g (F a)) = some (F b)
    cases e : f a with
    | none =>
      rw [e] at run
      have h : ∀ j, (flip bind f)^[j] (none : Option X) = none := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl
      rw [h] at run
      contradiction
    | some c =>
      rw [step a c e]
      rw [e] at run
      exact ih c run

lemma singleton_init (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = Function.update (fun k => ([] : List (M.Γ k))) M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList,h]

lemma singleton_halt (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = Function.update (fun k => ([] : List (M.Γ k))) M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList,h]

lemma translate_machine (M : FinTM2) {I L S : Type} [DecidableEq I] {B : I → Type}
    (i : M.K → I) (hi : Function.Injective i) (e : ∀ k, M.Γ k ≃ B (i k))
    (label : M.Λ → L) (exit : Option L)
    (put : M.σ → S) (get : S → M.σ) (read : ∀ x, get (put x) = x) :
    ∃ p : M.Λ → TM2.Stmt B L S,
      ∀ q : L → TM2.Stmt B L S, (∀ l, q (label l) = p l) →
      ∀ xs ys t, TM2OutputsInTime M xs (some ys) t →
        Nonempty (EvalsToInTime (TM2.step q)
          ⟨some (label M.main),put M.initialState,
            Function.update (fun _ => []) (i M.k₀) (xs.map (e M.k₀))⟩
          (some ⟨exit,put M.initialState,
            Function.update (fun _ => []) (i M.k₁) (ys.map (e M.k₁))⟩) t) := by
  obtain ⟨P,hit,miss,upd⟩ := packed_stacks i hi e
  have empty : P (fun _ => []) = fun _ => [] := by
    funext j
    by_cases h : ∃ k, i k = j
    · obtain ⟨k,rfl⟩ := h
      rw [hit]
      rfl
    · exact miss _ _ (not_exists.mp h)
  choose p hp using fun l => translate_stmt M i e label exit put get read P hit upd (M.m l)
  refine ⟨p,?_⟩
  intro q hq xs ys t h
  let F : M.Cfg → TM2.Cfg B L S := fun c =>
    ⟨c.l.elim exit (fun l => some (label l)),put c.var,P c.stk⟩
  have step : ∀ u v, M.step u = some v → TM2.step q (F u) = some (F v) := by
    rintro ⟨_|l,x,s⟩ v hv
    · contradiction
    · have eq : TM2.stepAux (M.m l) x s = v := Option.some.inj hv
      subst v
      change some (TM2.stepAux (q (label l)) (put x) (P s)) = _
      rw [hq,hp]
  have hrun := simulate_success _ _ F step (initList M xs) (haltList M ys) h.steps h.evals_in_steps
  have st : F (initList M xs) =
      ⟨some (label M.main),put M.initialState,
        Function.update (fun _ => []) (i M.k₀) (xs.map (e M.k₀))⟩ := by
    unfold F
    rw [singleton_init,upd,empty]
    rfl
  have fn : F (haltList M ys) =
      ⟨exit,put M.initialState,Function.update (fun _ => []) (i M.k₁) (ys.map (e M.k₁))⟩ := by
    unfold F
    rw [singleton_halt,upd,empty]
    rfl
  rw [st,fn] at hrun
  exact ⟨⟨⟨h.steps,hrun⟩,h.steps_le_m⟩⟩

lemma shared_input (M N : FinTM2) (bridge : N.Γ N.k₀ ≃ M.Γ M.k₁) :
    let B : M.K ⊕ N.K → Type := Sum.elim M.Γ N.Γ
    ∃ (i : N.K → M.K ⊕ N.K) (_ : Function.Injective i) (e : ∀ k, N.Γ k ≃ B (i k)),
      ∀ ys : List (N.Γ N.k₀),
        Function.update (fun j => ([] : List (B j))) (i N.k₀) (ys.map (e N.k₀)) =
        Function.update (fun j => ([] : List (B j))) (Sum.inl M.k₁) (ys.map bridge) := by
  intro B
  let i : N.K → M.K ⊕ N.K := fun k => if k = N.k₀ then .inl M.k₁ else .inr k
  have hi : Function.Injective i := by
    intro x y eq
    by_cases hx : x = N.k₀ <;> by_cases hy : y = N.k₀ <;> simp_all [i]
  have make (k : N.K) : ∃ u : N.Γ k ≃ B (i k), ∀ h : k = N.k₀, ∀ xs : List (N.Γ k),
      Function.update (fun j => ([] : List (B j))) (i k) (xs.map u) =
      Function.update (fun j => ([] : List (B j))) (Sum.inl M.k₁)
        ((h ▸ xs : List (N.Γ N.k₀)).map bridge) := by
    by_cases hk : k = N.k₀
    · subst k
      have hit : i N.k₀ = .inl M.k₁ := if_pos rfl
      rw [hit]
      exact ⟨bridge,fun _ _ => rfl⟩
    · have miss : i k = .inr k := if_neg hk
      rw [miss]
      exact ⟨Equiv.refl _,fun h => (hk h).elim⟩
  choose e he using make
  exact ⟨i,hi,e,he _ rfl⟩

/-- There is no copying overhead. The machines run for the sum of their
times, even if the second machine uses its input stack for output. -/
lemma merge_machines (M N : FinTM2) (bridge : N.Γ N.k₀ ≃ M.Γ M.k₁) :
    ∃ (R : FinTM2) (u : M.Γ M.k₀ ≃ R.Γ R.k₀) (v : N.Γ N.k₁ ≃ R.Γ R.k₁),
      ∀ (xs : List (M.Γ M.k₀)) (ys : List (N.Γ N.k₀)) (zs : List (N.Γ N.k₁)) (t w : ℕ),
        TM2OutputsInTime M xs (some (ys.map bridge)) t →
        TM2OutputsInTime N ys (some zs) w →
        Nonempty (TM2OutputsInTime R (xs.map u) (some (zs.map v)) (w+t)) := by
  let B : M.K ⊕ N.K → Type := Sum.elim M.Γ N.Γ
  obtain ⟨i,hi,e,he⟩ := shared_input M N bridge
  let left (k : M.K) : M.Γ k ≃ B (.inl k) := Equiv.refl _
  obtain ⟨p,hp⟩ := translate_machine M (B:=B) Sum.inl Sum.inl_injective left
    (Sum.inl : M.Λ → M.Λ ⊕ N.Λ) (some (.inr N.main))
    (fun x => (x,N.initialState)) Prod.fst (fun _ => rfl)
  obtain ⟨q,hq⟩ := translate_machine N (B:=B) i hi e
    (Sum.inr : N.Λ → M.Λ ⊕ N.Λ) none
    (fun x => (M.initialState,x)) Prod.snd (fun _ => rfl)
  let prog := Sum.elim p q
  let _ := M.kFin
  let _ := N.kFin
  let _ := M.ΛFin
  let _ := N.ΛFin
  let _ := M.σFin
  let _ := N.σFin
  let R : FinTM2 :=
    { K := M.K ⊕ N.K
      k₀ := .inl M.k₀
      k₁ := i N.k₁
      Γ := B
      Λ := M.Λ ⊕ N.Λ
      main := .inl M.main
      σ := M.σ × N.σ
      initialState := (M.initialState,N.initialState)
      Γk₀Fin := M.Γk₀Fin
      m := prog }
  refine ⟨R,left M.k₀,e N.k₁,?_⟩
  intro xs ys zs t w hx hy
  obtain ⟨l⟩ := hp prog (fun _ => rfl) _ _ _ hx
  obtain ⟨r⟩ := hq prog (fun _ => rfl) _ _ _ hy
  have done (ws : List (M.Γ M.k₁)) : ws.map (left M.k₁) = ws := by
    change ws.map id = ws
    exact List.map_id _
  erw [done,← he ys] at l
  let h := EvalsToInTime.trans _ _ _ _ _ _ l r
  have st (a : List (R.Γ R.k₀)) : initList R a =
      ⟨some R.main,R.initialState,Function.update (fun _ => []) R.k₀ a⟩ := by
    rw [← singleton_init]
    rfl
  have fn (a : List (R.Γ R.k₁)) : haltList R a =
      ⟨none,R.initialState,Function.update (fun _ => []) R.k₁ a⟩ := by
    rw [← singleton_halt]
    rfl
  change Nonempty (EvalsToInTime R.step (initList R _) (some (haltList R _)) _)
  rw [st,fn]
  exact ⟨h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H2.lean#L1341-L1429 (via LTS Wiki)
-- Use existential per-statement bounds so the syntax has no auxiliary definitions.
lemma local_rate {K L S : Type} [DecidableEq K] {Γ : K → Type} (q : TM2.Stmt Γ L S) :
    ∃ c : ℕ, ∀ (v : S) (s : ∀ k, List (Γ k)) (j : K),
      ((TM2.stepAux q v s).stk j).length ≤ (s j).length + c := by
  induction q with
  | halt | goto => exact ⟨0,fun _ _ _ => le_rfl⟩
  | load f q ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c,fun v s j => h _ _ _⟩
  | peek k f q ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c,fun v s j => h _ _ _⟩
  | push k f q ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c+1,?_⟩
    intro v s j
    have H := h v (Function.update s k (f v :: s k)) j
    rw [TM2.stepAux]
    by_cases he : j = k
    · subst j
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H
    · rw [Function.update_of_ne he] at H
      exact H.trans (Nat.add_le_add_left (Nat.le_succ c) _)
  | pop k f q ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c,?_⟩
    intro v s j
    rw [TM2.stepAux]
    apply (h _ _ _).trans
    apply Nat.add_le_add_right
    by_cases he : j = k
    · subst j; simp
    · rw [Function.update_of_ne he]
  | branch f q r ih ir =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨d,k⟩ := ir
    refine ⟨max c d,?_⟩
    intro v s j
    rw [TM2.stepAux]
    cases f v
    · exact (k v s j).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (h v s j).trans (Nat.add_le_add_left (le_max_left _ _) _)

lemma output_length_le (M : FinTM2) : ∃ c : ℕ,
    ∀ (xs : List (M.Γ M.k₀)) (ys : List (M.Γ M.k₁)) (t : ℕ),
      TM2OutputsInTime M xs (some ys) t → ys.length ≤ xs.length + t * c := by
  let _ := M.ΛFin
  choose cost bound using fun l => local_rate (M.m l)
  let rate := Finset.univ.sup cost
  let len := fun x : Option M.Cfg => x.elim 0 (fun c => (c.stk M.k₁).length)
  have inc (x : Option M.Cfg) : len ((flip bind M.step) x) ≤ len x + rate := by
    rcases x with _|⟨_|l,v,s⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (bound l v s M.k₁).trans
        (Nat.add_le_add_left (Finset.le_sup (f:=cost) (Finset.mem_univ l)) _)
  have allsteps (n : ℕ) (x : Option M.Cfg) :
      len ((flip bind M.step)^[n] x) ≤ len x + n * rate := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
      exact (inc _).trans (Nat.add_le_add_right ih _)
  refine ⟨rate,?_⟩
  intro xs ys t run
  have h := allsteps run.steps (some (initList M xs))
  rw [run.evals_in_steps] at h
  have start (k : M.K) : ((initList M xs).stk k).length ≤ xs.length := by
    by_cases eq : k = M.k₀
    · subst k; simp [initList]
    · simp [initList,eq]
  change ((haltList M ys).stk M.k₁).length ≤ ((initList M xs).stk M.k₁).length + _ at h
  simpa [haltList] using h.trans (Nat.add_le_add (start M.k₁) (Nat.mul_le_mul_right rate run.steps_le_m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H2.lean#L2560-L2565 (via LTS Wiki)
lemma eval_le_eval (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H2.lean#L2569-L2607 (via LTS Wiki)
-- Share the output stack directly and use the sum of the two clocks.
lemma compose_witnesses {α β γ A B C : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List C} {f : α → β} {g : β → γ}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let bridge := G.inputAlphabet.trans F.outputAlphabet.symm
  obtain ⟨R,u,v,run⟩ := merge_machines F.tm G.tm bridge
  obtain ⟨rate,hr⟩ := output_length_le F.tm
  let bound := Polynomial.X + F.time * Polynomial.C rate
  refine ⟨{ tm := R
            inputAlphabet := u.symm.trans F.inputAlphabet
            outputAlphabet := v.symm.trans G.outputAlphabet
            time := G.time.comp bound + F.time
            outputsFun := fun x => Classical.choice ?_ }⟩
  let xs := (ea x).map F.inputAlphabet.invFun
  let ys := (eb (f x)).map G.inputAlphabet.invFun
  let zs := (ec (g (f x))).map G.outputAlphabet.invFun
  have he : ys.map bridge = (eb (f x)).map F.outputAlphabet.invFun := by
    simp [ys,bridge,List.map_map,Function.comp_def,Equiv.invFun_as_coe]
  have hx : TM2OutputsInTime F.tm xs (some (ys.map bridge)) (F.time.eval (ea x).length) := by
    rw [he]
    exact F.outputsFun x
  have hy : TM2OutputsInTime G.tm ys (some zs) (G.time.eval (eb (f x)).length) :=
    G.outputsFun (f x)
  have le : (eb (f x)).length ≤ bound.eval (ea x).length := by
    simpa [bound,xs,ys] using hr _ _ _ hx
  obtain ⟨h⟩ := run _ _ _ _ _ hx hy
  have map {U V W : Type} (a : U ≃ V) (b : U ≃ W) (z : List W) :
      z.map (a.symm.trans b).invFun = (z.map b.invFun).map a := by
    rw [List.map_map]
    rfl
  rw [map u F.inputAlphabet,map v G.outputAlphabet]
  refine ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans ?_⟩⟩
  rw [Polynomial.eval_add,Polynomial.eval_comp]
  exact Nat.add_le_add_right (eval_le_eval G.time le) _


/-! ## Transduction, validity of the promise, and the decision bit -/

theorem main : H1 → H2 → type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  classical
  intro h1 h2
  let Rect := Σ n : ℕ, Σ m : ℕ, Fin n → Fin m → Bool
  let pack (M : Rect) :=
    delimit (Computability.encodeNat M.1) ++ delimit (Computability.encodeNat M.2.1) ++
      (List.finRange M.1).flatMap (fun i => (List.finRange M.2.1).map (M.2.2 i))
  let pair (p : Rect × Rect) := delimit (pack p.1) ++ pack p.2
  let square (n : ℕ) (A : Fin n → Fin n → Bool) :=
    delimit (Computability.encodeNat n) ++
      (List.finRange n).flatMap (fun i => (List.finRange n).map (A i))
  let build (n r : ℕ) (A : Fin n → Fin n → Bool) :=
    let ix : Fin (n*r+n*n*2) ≃ ((Fin n × Fin r) ⊕ ((Fin n × Fin n) × Bool)) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm
        (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finTwoEquiv)))
    fun (i : Fin n) (j : Fin (n*r+n*n*2)) =>
      Sum.elim (fun p => decide (i = p.1))
        (fun p =>
          if p.2 then !(A p.1.1 p.1.2) && decide (i = p.1.2)
          else xor (decide (i = p.1.1)) (A p.1.1 p.1.2 && decide (i = p.1.2)))
        (ix j)
  let expand (d n : ℕ) (A : Fin n → Fin n → Bool) : Rect :=
    let r := 2*(n+1)^d + 5
    ⟨n,n*r+n*n*2,build n r A⟩
  let weight (n m : ℕ) (M : Fin n → Fin m → Bool) (x : Fin n → ZMod 2) :=
    ∑ j, (∑ i, if M i j then x i else 0).val
  let good (d n m : ℕ) (M : Fin n → Fin m → Bool) :=
    let r := 2*(n+1)^d + 5
    (∀ j, (univ.filter fun i => M i j = true).card ≤ 2) ∧
    (∀ x : Fin n → ZMod 2, r * (∑ i, (x i : ZMod 2).val) ≤ weight n m M x ∧
      weight n m M x ≤ (r+2*n) * (∑ i, (x i).val)) ∧
    ∀ i : Fin n, weight n m M (fun j => if j = i then 1 else 0) = r+2*n
  let law (n r : ℕ) (A : Fin n → Fin n → Bool) (w : (Fin n → ZMod 2) → ℕ) :=
    ∀ x : Fin n → ZMod 2,
      r * (∑ i, (x i).val) ≤ w x ∧
      w x + 2*(∑ i, ∑ j, if A i j then (x i).val*(x j).val else 0) =
        (r+2*n) * (∑ i, (x i).val)
  obtain ⟨d,hd,f,⟨F⟩,hf⟩ := h2
  obtain ⟨T,q,ht⟩ := h1 d
  let bits (g : FiniteGraph) := fun i j => decide (g.graph.Adj i j)
  let transform (g : FiniteGraph) := expand d g.n (bits g)
  let send := fun p : FiniteGraph × FiniteGraph => (transform p.1, transform p.2)
  have hs (g : FiniteGraph) : encodeGraph g = square g.n (bits g) := rfl
  have machine : Nonempty (TM2ComputableInPolyTime encodeGraphPair pair send) := by
    refine ⟨{ toTM2ComputableAux := T
              time := q
              outputsFun := fun p => Classical.choice ?_ }⟩
    rw [encodeGraphPair, hs, hs]
    exact ht _ _ (bits p.1) (bits p.2)
  have cert (g : FiniteGraph) :
      let n := g.n
      let r := 2*(n+1)^d+5
      let M := build n r (bits g)
      good d n (n*r+n*n*2) M ∧ law n r (bits g) (weight n _ M) := by
    intro n r M
    have hdiag (i) : bits g i i = false := by simp [bits]
    obtain ⟨sparse,identity⟩ := sparse_weight n r (bits g) hdiag
    refine ⟨⟨sparse,?_,?_⟩,identity⟩
    · intro x
      exact ⟨(identity x).1, (Nat.le_add_right _ _).trans (identity x).2.le⟩
    · intro i
      exact vertex_weight (bits g) (weight n _ M) r hdiag identity i
  have decides : f ∘ send = isIsomorphic := by
    funext p
    obtain ⟨G,H⟩ := p
    obtain ⟨vg,wg⟩ := cert G
    obtain ⟨vh,wh⟩ := cert H
    have he := hf _ _ _ _ _ _ vg vh
    have hm := abstract_iso d hd G.graph H.graph (bits G) (bits H)
      (by intros; simp [bits]) (by intros; simp [bits]) _ _ wg wh _ he.1 he.2
    apply Bool.eq_iff_iff.mpr
    refine hm.trans ?_
    simp [isIsomorphic]
  obtain ⟨S⟩ := machine
  have answer := compose_witnesses S F
  rw [decides] at answer
  exact answer

end OMA.R_wpc_graph_isomorphism_in_p_R3

