import OMAStatements.S_mo_258512
import Mathlib

open OMA.S_mo_258512 QuantumNormalize QuantumExterior
open scoped MonoidAlgebra

namespace OMA.Mo258512

variable {K : Type} [Field K] {n : ℕ}
variable {m : Exp n} {s : Fin n → Fin n → Kˣ} {R : List (Bin K n)}
variable {P : Finset (Finset (Fin n))}

private theorem eval_append {A : Type*} [Ring A] (x : Fin n → A) (u v) :
    eval x (u ++ v) = eval x u * eval x v := by
  simp [eval, List.prod_append]

private theorem eval_replicate {A : Type*} [Ring A] (x : Fin n → A) (i) (k : ℕ) :
    eval x (List.replicate k i) = x i ^ k := by
  simp [eval]

private theorem mk_eval (w : List (Fin n)) :
    RingQuot.mkAlgHom K (SparseRel m s R P) (eval (FreeAlgebra.ι K) w) =
      eval (sparseGen m s R P) w := by
  induction w with
  | nil => simp [eval]
  | cons i w ih =>
    simp only [eval, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [ih]
    rfl

private theorem free_eval_equiv (w : List (Fin n)) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (eval (FreeAlgebra.ι K) w) =
      MonoidAlgebra.of K (FreeMonoid (Fin n)) (FreeMonoid.ofList w) := by
  induction w with
  | nil => simp only [eval, List.map_nil, List.prod_nil, map_one,
      show FreeMonoid.ofList ([] : List (Fin n)) = 1 from rfl]
  | cons i w ih =>
    have h : FreeMonoid.ofList (i :: w) = FreeMonoid.of i * FreeMonoid.ofList w := rfl
    have he : eval (FreeAlgebra.ι K) (i :: w) =
        FreeAlgebra.ι K i * eval (FreeAlgebra.ι K) w := rfl
    rw [h, map_mul, he, map_mul, ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

private theorem free_induction {C : Free K n → Prop} (x : Free K n)
    (word : ∀ w, C (eval (FreeAlgebra.ι K) w)) (add : ∀ a b, C a → C b → C (a + b))
    (smul : ∀ (k : K) a, C a → C (k • a)) : C x := by
  let e : Free K n ≃ₐ[K] K[FreeMonoid (Fin n)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  apply e.symm_apply_apply x ▸ (show C (e.symm (e x)) from ?_)
  induction e x using MonoidAlgebra.induction_on with
  | of a =>
    have h := free_eval_equiv (K := K) a.toList
    rw [FreeMonoid.ofList_toList] at h
    change e (eval (FreeAlgebra.ι K) a.toList) = _ at h
    rw [← h, e.symm_apply_apply]
    exact word _
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | smul k a ha => simpa only [map_smul] using smul k _ ha

private theorem quotient_induction {C : SparseQ m s R P → Prop} (x : SparseQ m s R P)
    (word : ∀ w, C (eval (sparseGen m s R P) w)) (add : ∀ a b, C a → C b → C (a + b))
    (smul : ∀ (k : K) a, C a → C (k • a)) : C x := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (SparseRel m s R P) x
  induction x using free_induction with
  | word w => rw [mk_eval]; exact word w
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | smul k a ha => simpa only [map_smul] using smul k _ ha

private noncomputable def freeFunctional (f : List (Fin n) → K) : Free K n →ₗ[K] K :=
  (Finsupp.linearCombination K (fun a : FreeMonoid (Fin n) => f a.toList)).comp
    ((MonoidAlgebra.coeffLinearEquiv K).toLinearMap.comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)

private theorem freeFunctional_word (f : List (Fin n) → K) (w : List (Fin n)) :
    freeFunctional f (eval (FreeAlgebra.ι K) w) = f w := by
  change Finsupp.linearCombination K _
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (eval (FreeAlgebra.ι K) w)).coeff) = _
  rw [free_eval_equiv]
  simp [MonoidAlgebra.of_apply]

/-- Word functionals descend when they respect every relation inside arbitrary contexts. -/
private noncomputable def wordFunctional (f : List (Fin n) → K)
    (hp : ∀ i u v, f (u ++ List.replicate (m i + 1) i ++ v) = 0)
    (hs : ∀ i j, i ≠ j → {i, j} ∈ P → ∀ u v,
      (s j i : K) * f (u ++ [i, j] ++ v) = (s i j : K) * f (u ++ [j, i] ++ v))
    (he : ∀ r ∈ R, ∀ u v, f (u ++ r.src ++ v) = (r.scalar : K) * f (u ++ r.dst ++ v)) :
    SparseQ m s R P →ₗ[K] K := by
  let L := freeFunctional f
  have ctx : ∀ {a b : Free K n}, SparseRel m s R P a b → ∀ u v : Free K n,
      L (u * a * v) = L (u * b * v) := by
    intro a b hab u v
    induction u using free_induction with
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | smul k x hx => simp only [smul_mul_assoc, map_smul, hx]
    | word u =>
      induction v using free_induction with
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | smul k x hx => simp only [mul_smul_comm, map_smul, hx]
      | word v =>
        change freeFunctional f (eval (FreeAlgebra.ι K) u * a * eval (FreeAlgebra.ι K) v) =
          freeFunctional f (eval (FreeAlgebra.ι K) u * b * eval (FreeAlgebra.ι K) v)
        cases hab with
        | power i =>
          simpa only [← eval_replicate, ← eval_append, mul_zero, zero_mul,
            map_zero, freeFunctional_word] using hp i u v
        | swap i j hij hijP =>
          have w (i j : Fin n) :
              eval (FreeAlgebra.ι K) [i, j] = FreeAlgebra.ι K i * FreeAlgebra.ι K j := by
            simp [eval]
          simpa only [← w, mul_smul_comm, smul_mul_assoc, ← eval_append, map_smul,
            smul_eq_mul, freeFunctional_word] using hs i j hij hijP u v
        | extra r hr =>
          simpa only [mul_smul_comm, smul_mul_assoc, ← eval_append, map_smul,
            smul_eq_mul, freeFunctional_word] using he r hr u v
  have rel : ∀ {a b : Free K n}, RingQuot.Rel (SparseRel m s R P) a b →
      ∀ u v : Free K n, L (u * a * v) = L (u * b * v) := by
    intro a b h
    induction h with
    | of h => exact ctx h
    | add_left h ih => intro u v; simp only [mul_add, add_mul, map_add, ih]
    | mul_left h ih => intro u v; simpa only [mul_assoc] using ih u (_ * v)
    | mul_right h ih => intro u v; simpa only [mul_assoc] using ih (u * _) v
  let fn : SparseQ m s R P → K := fun ⟨x⟩ => Quot.lift L (fun _ _ h => by simpa using rel h 1 1) x
  have fn_mk (a : Free K n) : fn (RingQuot.mkAlgHom K (SparseRel m s R P) a) = L a := by
    simp [fn, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def]
  exact
    { toFun := fn
      map_add' := by
        intro x y
        obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (SparseRel m s R P) x
        obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective K (SparseRel m s R P) y
        rw [← map_add, fn_mk, fn_mk, fn_mk, map_add]
      map_smul' := by
        intro k x
        obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (SparseRel m s R P) x
        rw [← map_smul, fn_mk, fn_mk, map_smul, RingHom.id_apply] }

private theorem wordFunctional_apply (f : List (Fin n) → K) (hp) (hs) (he) (w) :
    (wordFunctional (m := m) (s := s) (R := R) (P := P) f hp hs he) (eval (sparseGen m s R P) w) = f w := by
  rw [← mk_eval]
  change Quot.lift _ _ _ = _
  simp [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def, freeFunctional_word]

private theorem extra_support (hR : ∀ r ∈ R, 3 ≤ r.src.length)
    {r : Bin K n} (hr : r ∈ R) (i j : Fin n)
    (h : ∀ a ∈ r.src, a ∈ ({i, j} : Finset (Fin n))) : False := by
  have hc : r.src.toFinset.card ≤ ({i, j} : Finset (Fin n)).card :=
    Finset.card_le_card (by simpa only [Finset.subset_iff, List.mem_toFinset] using h)
  rw [List.toFinset_card_of_nodup r.nodup] at hc
  have hp := Finset.card_insert_le i ({j} : Finset (Fin n))
  rw [Finset.card_singleton] at hp
  have := hR r hr
  omega

/-- If a pair has no swap relation, alternating words on that pair survive. -/
private theorem covered_of_nilpotent (hm : ∀ i, 1 ≤ m i)
    (hR : ∀ r ∈ R, 3 ≤ r.src.length) (h : nilpotentWords m s R P) : covered P := by
  classical
  intro i j hij
  by_contra hedge
  obtain ⟨L, hL⟩ := h
  have words (k : ℕ) (a b : Fin n) (hab : a ≠ b) :
      ∃ w : List (Fin n), w.length = k ∧ (∀ t ∈ w, t ∈ ({a, b} : Finset (Fin n))) ∧
        w.IsChain (· ≠ ·) ∧ (∀ t ∈ w.head?, t = a) := by
    induction k generalizing a b with
    | zero => exact ⟨[], rfl, by simp, .nil, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, hwmem, hwchain, hwhead⟩ := ih b a hab.symm
      refine ⟨a :: w, by simp [hw], ?_, hwchain.cons ?_, by simp⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · simp
        · simpa only [Finset.pair_comm b a] using hwmem t ht
      · intro t ht
        simpa [hwhead t ht] using hab
  obtain ⟨w, hw, hwmem, hwchain, _⟩ := words L i j hij
  let f (z : List (Fin n)) : K := if z = w then 1 else 0
  have power (a : Fin n) (u v : List (Fin n)) : f (u ++ List.replicate (m a + 1) a ++ v) = 0 := by
    apply if_neg
    intro heq
    have hc : (u ++ List.replicate (m a + 1) a ++ v).IsChain (· ≠ ·) := heq ▸ hwchain
    have hc := hc.left_of_append.right_of_append
    obtain ⟨k, hk⟩ : ∃ k, m a = k + 1 := ⟨m a - 1, by have := hm a; omega⟩
    rw [hk] at hc
    exact (List.isChain_pair.mp (hc.take 2)) rfl
  have swap (a b : Fin n) (hab : a ≠ b) (hP : {a, b} ∈ P) (u v) :
      f (u ++ [a, b] ++ v) = 0 := by
    apply if_neg
    intro heq
    have ha := hwmem a (heq ▸ (by simp : a ∈ u ++ [a, b] ++ v))
    have hb := hwmem b (heq ▸ (by simp : b ∈ u ++ [a, b] ++ v))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hedge hP
    · apply hedge
      rwa [Finset.pair_comm] at hP
    · exact hab rfl
  have extra (r : Bin K n) (hr : r ∈ R) (z : List (Fin n))
      (hz : r.src.Perm z) (u v) : f (u ++ z ++ v) = 0 := by
    apply if_neg
    intro heq
    apply extra_support hR hr i j
    intro a ha
    exact hwmem a (heq ▸ (by simp [hz.mem_iff.mp ha] : a ∈ u ++ z ++ v))
  let T := wordFunctional (m := m) (s := s) (R := R) (P := P) f power
    (fun a b hab hP u v => by
      have hP' : {b, a} ∈ P := by simpa only [Finset.pair_comm b a] using hP
      rw [swap a b hab hP u v, swap b a hab.symm hP' u v, mul_zero, mul_zero])
    (fun r hr u v => by rw [extra r hr _ (List.Perm.refl _) u v, extra r hr _ r.perm u v, mul_zero])
  have ht : T (eval (sparseGen m s R P) w) = 1 := by rw [wordFunctional_apply]; simp [f]
  rw [hL w hw.ge, map_zero] at ht
  exact zero_ne_one ht

private theorem q_power (i : Fin n) : sparseGen m s R P i ^ (m i + 1) = (0 : SparseQ m s R P) := by
  simpa only [map_pow, map_zero, sparseGen] using
    (RingQuot.mkAlgHom_rel (S := K) (SparseRel.power (m := m) (s := s) (R := R) (pairs := P) i))

private theorem q_swap (i j : Fin n) (h : i ≠ j) (hP : {i, j} ∈ P) :
    (s j i : K) • (sparseGen m s R P i * sparseGen m s R P j) =
      (s i j : K) • (sparseGen m s R P j * sparseGen m s R P i) := by
  simpa only [map_smul, map_mul, sparseGen] using
    (RingQuot.mkAlgHom_rel (S := K) (SparseRel.swap (m := m) (s := s) (R := R) (pairs := P) i j h hP))

private theorem q_extra (r : Bin K n) (hr : r ∈ R) :
    eval (sparseGen m s R P) r.src = (r.scalar : K) • eval (sparseGen m s R P) r.dst := by
  simpa only [map_smul, mk_eval] using
    (RingQuot.mkAlgHom_rel (S := K) (SparseRel.extra (m := m) (s := s) (R := R) (pairs := P) r hr))

private theorem weight_append (i : Fin n) (u v : List (Fin n)) :
    weight s i (u ++ v) = weight s i u * weight s i v := by
  simp [weight, List.prod_append]

private def cross (s : Fin n → Fin n → Kˣ) (u v : List (Fin n)) :=
  (u.map fun i => weight s i v).prod

private theorem coeff_append (u v : List (Fin n)) :
    coeff s (u ++ v) = coeff s u * coeff s v * cross s u v := by
  induction u with
  | nil => simp [coeff, cross]
  | cons i u ih =>
    simp only [List.cons_append, coeff, cross, List.map_cons, List.prod_cons, weight_append, ih]
    ac_rfl

private theorem coeff_context {u v : List (Fin n)} (h : u.Perm v) (a b : List (Fin n)) :
    ∃ c : Kˣ, coeff s (a ++ u ++ b) = c * coeff s u ∧
      coeff s (a ++ v ++ b) = c * coeff s v := by
  have ha : cross s a u = cross s a v := by
    unfold cross
    congr 1
    apply List.map_congr_left
    intro i _
    exact (h.map _).prod_eq
  have hb : cross s (a ++ u) b = cross s (a ++ v) b :=
    ((h.append_left a).map _).prod_eq
  refine ⟨coeff s a * cross s a u * coeff s b * cross s (a ++ u) b, ?_, ?_⟩
  · rw [coeff_append, coeff_append]; ac_rfl
  · rw [coeff_append, coeff_append, ← ha, ← hb]; ac_rfl

private noncomputable def normWord (w : List (Fin n)) : SparseQ m s R P :=
  (coeff s w)⁻¹ • eval (sparseGen m s R P) w

private theorem eval_eq_smul_norm (w : List (Fin n)) :
    eval (sparseGen m s R P) w = coeff s w • normWord w := by
  rw [normWord, smul_smul, mul_inv_cancel, one_smul]

private theorem normWord_cons (i : Fin n) (w : List (Fin n)) :
    normWord (i :: w) = (weight s i w)⁻¹ • (sparseGen m s R P i * normWord w) := by
  simp only [normWord, coeff, eval, List.map_cons, List.prod_cons, mul_inv_rev, Units.smul_def,
    mul_smul_comm, smul_smul, Units.val_mul, mul_comm]

/-- Dividing by the pairwise weight makes the image of a word permutation-invariant. -/
private theorem normWord_perm (hP : covered P) {u v : List (Fin n)} (h : u.Perm v) :
    (normWord u : SparseQ m s R P) = normWord v := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    rw [normWord_cons, normWord_cons, ih,
      show weight s i _ = weight s i _ from (h.map (s i)).prod_eq]
  | swap x y w =>
    by_cases hxy : x = y
    · subst y; rfl
    have hyx : y ≠ x := Ne.symm hxy
    have hs := q_swap (m := m) (s := s) (R := R) (P := P) y x hyx (hP y x hyx)
    have hweight (i j : Fin n) : weight s i (j :: w) = s i j * weight s i w := rfl
    simp only [normWord_cons, hweight, mul_inv_rev, Units.smul_def, mul_smul_comm,
      smul_smul, ← mul_assoc, ← Units.val_mul]
    let c : Kˣ := ((s x y)⁻¹ * (s y x)⁻¹) * ((weight s y w)⁻¹ * (weight s x w)⁻¹)
    have h₁ : (weight s y w)⁻¹ * (s y x)⁻¹ * (weight s x w)⁻¹ = c * s x y := by
      calc
        _ = ((s x y)⁻¹ * s x y) * ((weight s y w)⁻¹ * (s y x)⁻¹ * (weight s x w)⁻¹) := by simp
        _ = _ := by dsimp [c]; ac_rfl
    have h₂ : (weight s x w)⁻¹ * (s x y)⁻¹ * (weight s y w)⁻¹ = c * s y x := by
      calc
        _ = ((s y x)⁻¹ * s y x) * ((weight s x w)⁻¹ * (s x y)⁻¹ * (weight s y w)⁻¹) := by simp
        _ = _ := by dsimp [c]; ac_rfl
    rw [h₁, h₂]
    simp only [Units.val_mul, ← smul_smul]
    have ht := congrArg (fun z : SparseQ m s R P => z * normWord w) hs
    change ((s x y : K) • (sparseGen m s R P y * sparseGen m s R P x)) * normWord w =
      ((s y x : K) • (sparseGen m s R P x * sparseGen m s R P y)) * normWord w at ht
    rw [smul_mul_assoc, smul_mul_assoc] at ht
    rw [ht]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂


private abbrev Degree (n : ℕ) := Multiset (Fin n)

private noncomputable def mon (d : Degree n) : SparseQ m s R P := normWord d.toList

private theorem mon_word (hP : covered P) (w : List (Fin n)) :
    (mon (w : Degree n) : SparseQ m s R P) = normWord w := by
  apply normWord_perm hP
  exact Multiset.coe_eq_coe.mp (Multiset.coe_toList _)

private theorem mon_cons (hP : covered P) (i : Fin n) (d : Degree n) :
    (sparseGen m s R P i * mon d : SparseQ m s R P) = weight s i d.toList • mon (i ::ₘ d) := by
  have H := mon_word (m := m) (s := s) (R := R) hP (i :: d.toList)
  rw [← Multiset.cons_coe, Multiset.coe_toList, normWord_cons] at H
  rw [H, smul_smul, mul_inv_cancel, one_smul, mon]

private def topDegree (m : Exp n) : Degree n :=
  ∑ i : Fin n, Multiset.replicate (m i) i

private theorem count_top (i : Fin n) : (topDegree m).count i = m i := by
  classical
  have aux (I : Finset (Fin n)) :
      (∑ j ∈ I, Multiset.replicate (m j) j).count i =
        ∑ j ∈ I, (Multiset.replicate (m j) j).count i := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I hj ih => simp [Finset.sum_insert, hj, ih, Multiset.count_add]
  simp [topDegree, aux, Multiset.count_replicate]

private def good (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (d : Degree n) : Prop :=
  d ≤ topDegree m ∧ ∀ r ∈ R, (r.src : Degree n) ≤ d → fits s r

private theorem context_le (u w v : List (Fin n)) : (w : Degree n) ≤ (u ++ w ++ v : List (Fin n)) := by
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  exact (le_add_self).trans le_self_add

private theorem eq_context_degree {u v : List (Fin n)} (h : u.Perm v) (a b : List (Fin n)) :
    ((a ++ u ++ b : List (Fin n)) : Degree n) = (a ++ v ++ b : List (Fin n)) :=
  Multiset.coe_eq_coe.mpr ((h.append_left a).append_right b)

private noncomputable def probe (d : Degree n) (hd : good m s R d) : SparseQ m s R P →ₗ[K] K := by
  classical
  let f (w : List (Fin n)) : K := if (w : Degree n) = d then (coeff s w : K) else 0
  refine wordFunctional f ?_ ?_ ?_
  · intro i u v
    apply if_neg
    intro heq
    have H := context_le u (List.replicate (m i + 1) i) v
    rw [heq, Multiset.coe_replicate] at H
    have hc := Multiset.count_le_of_le i (H.trans hd.1)
    rw [count_top, Multiset.count_replicate_self] at hc
    omega
  · intro i j _ _ u v
    have h := List.Perm.swap j i ([] : List (Fin n))
    obtain ⟨c, hc, hc'⟩ := coeff_context (s := s) h u v
    dsimp only [f]
    rw [← eq_context_degree h u v]
    split_ifs
    · simp only [hc, hc', coeff, weight, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Units.val_mul]
      ac_rfl
    · simp
  · intro r hr u v
    have he := eq_context_degree r.perm u v
    dsimp only [f]
    rw [← he]
    split_ifs with h
    · have hfit := hd.2 r hr (h ▸ context_le u r.src v)
      obtain ⟨c, hc, hc'⟩ := coeff_context (s := s) r.perm u v
      rw [hc, hc', show coeff s r.src = r.scalar * coeff s r.dst from hfit]
      simp only [Units.val_mul]
      ac_rfl
    · simp

private theorem probe_word {d : Degree n} (hd : good m s R d) (w : List (Fin n)) :
    probe (P := P) d hd (eval (sparseGen m s R P) w) =
      if (w : Degree n) = d then (coeff s w : K) else 0 := by
  unfold probe
  rw [wordFunctional_apply]

private theorem probe_mon {d : Degree n} (hd : good m s R d) (e : Degree n) :
    (probe (P := P) d hd) (mon e) = if e = d then 1 else 0 := by
  rw [mon, normWord, Units.smul_def, map_smul, probe_word, Multiset.coe_toList]
  split_ifs <;> simp [smul_eq_mul]

private theorem mon_zero_upward (hP : covered P) {a b : Degree n} (hle : a ≤ b)
    (ha : (mon a : SparseQ m s R P) = 0) : (mon b : SparseQ m s R P) = 0 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hle
  have hab : ((a.toList ++ c.toList : List (Fin n)) : Degree n) = a + c := by simp [← Multiset.coe_add]
  rw [← hab, mon_word hP, normWord, eval_append, eval_eq_smul_norm a.toList]
  change (coeff s (a.toList ++ c.toList))⁻¹ •
    ((coeff s a.toList • (mon a : SparseQ m s R P)) * eval (sparseGen m s R P) c.toList) = 0
  simp [ha]

/-- The nonzero multidegrees form the exponent box with the multiples of incompatible relations removed. -/
private theorem mon_ne_zero_iff (hP : covered P) (d : Degree n) :
    (mon d : SparseQ m s R P) ≠ 0 ↔ good m s R d := by
  classical
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · by_contra hb
      rw [Multiset.le_iff_count] at hb
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      rw [count_top] at hi
      have hl : Multiset.replicate (m i + 1) i ≤ d :=
        Multiset.le_count_iff_replicate_le.mp (by omega)
      apply hn (mon_zero_upward hP hl ?_)
      rw [← Multiset.coe_replicate, mon_word hP, normWord, eval_replicate, q_power, smul_zero]
    · intro r hr hl
      have he := q_extra (m := m) (s := s) (P := P) r hr
      have hn' : (mon (r.src : Degree n) : SparseQ m s R P) ≠ 0 := fun hz => hn (mon_zero_upward hP hl hz)
      rw [eval_eq_smul_norm r.src, eval_eq_smul_norm r.dst, ← mon_word hP r.src,
        ← mon_word hP r.dst, ← Multiset.coe_eq_coe.mpr r.perm, Units.smul_def,
        Units.smul_def, smul_smul] at he
      apply Units.ext
      exact smul_left_injective K hn' he
  · intro hd hz
    have h := probe_mon (P := P) hd d
    rw [hz, map_zero, if_pos rfl] at h
    exact zero_ne_one h

private theorem mem_socle (x : SparseQ m s R P) :
    x ∈ sparseSocle m s R P ↔ ∀ i, sparseGen m s R P i * x = 0 := by
  simp [sparseSocle]

private theorem good_zero : good m s R (0 : Degree n) := by
  refine ⟨zero_le, ?_⟩
  intro r _ h
  have hc := Multiset.card_le_card h
  rw [Multiset.coe_card, Multiset.card_zero] at hc
  have := r.mixed
  omega

private theorem good_pure (hR : ∀ r ∈ R, 3 ≤ r.src.length) (i : Fin n) :
    good m s R (Multiset.replicate (m i) i) := by
  constructor
  · rw [Multiset.le_iff_count]
    intro j
    rw [count_top, Multiset.count_replicate]
    split_ifs with h
    · subst j; exact le_rfl
    · exact Nat.zero_le _
  · intro r hr h
    exfalso
    apply extra_support hR hr i i
    intro a ha
    have H := Multiset.mem_of_le h (Multiset.mem_coe.mpr ha)
    simpa using Multiset.eq_of_mem_replicate H

private theorem extend_good {d : Degree n} (hd : good m s R d) :
    ∃ e, d ≤ e ∧ good m s R e ∧ ∀ i, ¬ good m s R (i ::ₘ e) := by
  classical
  let S := (Finset.Icc d (topDegree m)).filter (good m s R)
  have hS (x : Degree n) : x ∈ S ↔ d ≤ x ∧ good m s R x := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image S Multiset.card ⟨d, (hS d).mpr ⟨le_rfl, hd⟩⟩
  have he' := (hS e).mp he
  refine ⟨e, he'.1, he'.2, fun i hi => ?_⟩
  have h := hmax (i ::ₘ e) ((hS _).mpr ⟨he'.1.trans (Multiset.le_cons_self _ _), hi⟩)
  simp at h

private theorem mon_mem_socle (hP : covered P) (d : Degree n) (hd : ∀ i, ¬ good m s R (i ::ₘ d)) :
    (mon d : SparseQ m s R P) ∈ sparseSocle m s R P := by
  rw [mem_socle]
  intro i
  rw [mon_cons hP, not_ne_iff.mp (mt (mon_ne_zero_iff hP _).mp (hd i)), smul_zero]

/-- Every pure power of maximal exponent extends to a maximal surviving multidegree. -/
private theorem fits_of_socle (hm : ∀ i, 1 ≤ m i) (hP : covered P) (hR : ∀ r ∈ R, 3 ≤ r.src.length)
    (hs : Module.finrank K (sparseSocle m s R P) = 1) : ∀ r ∈ R, fits s r := by
  obtain ⟨e, _, he, hemax⟩ := extend_good (good_zero (m := m) (s := s) (R := R))
  have heQ := mon_mem_socle (m := m) (s := s) (R := R) hP e hemax
  have he0 := (mon_ne_zero_iff hP e).mpr he
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hs heQ he0
  have he_top : topDegree m ≤ e := by
    rw [Multiset.le_iff_count]
    intro i
    obtain ⟨d, hd, hdgood, hdmax⟩ := extend_good (s := s) (m := m) (good_pure hR i)
    have hdQ := mon_mem_socle (m := m) (s := s) (R := R) hP d hdmax
    rw [hspan, Submodule.mem_span_singleton] at hdQ
    obtain ⟨c, hc⟩ := hdQ
    have hde : e = d := by
      by_contra hne
      have h := congrArg (probe (P := P) d hdgood) hc
      rw [map_smul, probe_mon, probe_mon, if_neg hne, if_pos rfl, smul_zero] at h
      exact zero_ne_one h
    have hcount := Multiset.count_le_of_le i hd
    rwa [Multiset.count_replicate_self, ← hde, ← count_top (m := m) i] at hcount
  intro r hr
  apply he.2 r hr
  refine le_trans ?_ he_top
  rw [Multiset.le_iff_count]
  intro i
  exact (Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr r.nodup) i).trans
    (by rw [count_top]; exact hm i)

private theorem nilpotent_of_covered (hP : covered P) : nilpotentWords m s R P := by
  refine ⟨(topDegree m).card + 1, fun w hw => ?_⟩
  have hn : ¬ good m s R (w : Degree n) := by
    intro h
    have hc := Multiset.card_le_card h.1
    rw [Multiset.coe_card] at hc
    omega
  rw [eval_eq_smul_norm, ← mon_word hP, not_ne_iff.mp (mt (mon_ne_zero_iff hP _).mp hn), smul_zero]

private theorem probe_mul (hP : covered P) (i : Fin n) (d : Degree n)
    (hd : good m s R d) (hi : good m s R (i ::ₘ d)) (x : SparseQ m s R P) :
    probe (P := P) (i ::ₘ d) hi (sparseGen m s R P i * x) =
      (weight s i d.toList : K) * probe (P := P) d hd x := by
  have hmon (e : Degree n) :
      probe (P := P) (i ::ₘ d) hi (sparseGen m s R P i * mon e) =
      (weight s i d.toList : K) * probe (P := P) d hd (mon e) := by
    rw [mon_cons hP, Units.smul_def, map_smul, probe_mon, probe_mon]
    by_cases h : e = d
    · subst e; simp [smul_eq_mul]
    · rw [if_neg (fun H => h ((Multiset.cons_inj_right i).mp H)), if_neg h, smul_zero, mul_zero]
  induction x using quotient_induction with
  | word w =>
    rw [eval_eq_smul_norm, ← mon_word hP, Units.smul_def, mul_smul_comm, map_smul, map_smul, hmon]
    simp only [smul_eq_mul]
    ac_rfl
  | add x y hx hy =>
    simp only [mul_add, map_add, hx, hy]
  | smul k x hx =>
    simp only [mul_smul_comm, map_smul, hx, smul_eq_mul, mul_left_comm]

private noncomputable def coordinate (d : Degree n) : SparseQ m s R P →ₗ[K] K := by
  classical
  exact if h : good m s R d then probe d h else 0

private theorem coordinate_good {d : Degree n} (hd : good m s R d) :
    (coordinate d : SparseQ m s R P →ₗ[K] K) = probe d hd := by
  simp [coordinate, hd]

private theorem expansion (hP : covered P) (x : SparseQ m s R P) :
    x = ∑ d ∈ Finset.Iic (topDegree m), (coordinate d x : K) • (mon d : SparseQ m s R P) := by
  classical
  induction x using quotient_induction with
  | word w =>
    let e : Degree n := w
    by_cases he : good m s R e
    · have hterm (d : Degree n) (hne : d ≠ e) :
          (coordinate d (eval (sparseGen m s R P) w) : K) • (mon d : SparseQ m s R P) = 0 := by
        by_cases hd : good m s R d
        · rw [coordinate_good hd, probe_word, if_neg (Ne.symm hne), zero_smul]
        · simp [coordinate, hd]
      rw [Finset.sum_eq_single e (fun d _ hne => hterm d hne)]
      · rw [coordinate_good he, probe_word, if_pos (show (w : Degree n) = e from rfl), mon_word hP]
        simpa only [Units.smul_def] using (eval_eq_smul_norm (m := m) (s := s) (R := R) (P := P) w)
      · intro h
        exact (h (Finset.mem_Iic.mpr he.1)).elim
    · have hz : (mon e : SparseQ m s R P) = 0 := not_ne_iff.mp (mt (mon_ne_zero_iff hP e).mp he)
      rw [eval_eq_smul_norm, ← mon_word hP, show (w : Degree n) = e from rfl, hz, smul_zero]
      simp
  | add x y hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | smul k x hx =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum]
    exact congrArg (k • ·) hx

private theorem socle_of_fits (hP : covered P) (hf : ∀ r ∈ R, fits s r) :
    Module.finrank K (sparseSocle m s R P) = 1 := by
  classical
  have good_iff (d : Degree n) : good m s R d ↔ d ≤ topDegree m :=
    ⟨And.left, fun h => ⟨h, fun r hr _ => hf r hr⟩⟩
  have ht := (good_iff (topDegree m)).mpr le_rfl
  have htop : (mon (topDegree m) : SparseQ m s R P) ∈ sparseSocle m s R P := by
    apply mon_mem_socle hP
    intro i hi
    have h := Multiset.card_le_card hi.1
    simp at h
  have hzero (x : SparseQ m s R P) (hx : x ∈ sparseSocle m s R P) (d : Degree n)
      (hd : d ≤ topDegree m) (hne : d ≠ topDegree m) :
      (coordinate d x : K) = 0 := by
    have hex : ∃ i, d.count i < (topDegree m).count i := by
      by_contra hn
      push Not at hn
      exact hne (le_antisymm hd (Multiset.le_iff_count.mpr hn))
    obtain ⟨i, hi⟩ := hex
    have hle : i ::ₘ d ≤ topDegree m := by
      rw [Multiset.le_iff_count]
      intro j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa [Multiset.count_cons_of_ne hj] using Multiset.count_le_of_le j hd
    have hh := probe_mul hP i d ((good_iff d).mpr hd) ((good_iff _).mpr hle) x
    rw [(mem_socle x).mp hx i, map_zero, ← coordinate_good ((good_iff d).mpr hd)] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Units.ne_zero _)
  have heq : sparseSocle m s R P =
      Submodule.span K {(mon (topDegree m) : SparseQ m s R P)} := by
    apply le_antisymm
    · intro x hx
      have hh := expansion hP x
      rw [Finset.sum_eq_single (topDegree m)] at hh
      · exact Submodule.mem_span_singleton.mpr ⟨coordinate _ x, hh.symm⟩
      · intro d hd hne
        rw [hzero x hx d (Finset.mem_Iic.mp hd) hne, zero_smul]
      · simp
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr htop)
  rw [heq]
  exact finrank_span_singleton ((mon_ne_zero_iff hP _).mpr ht)

end OMA.Mo258512

open OMA.Mo258512 in
theorem OMA.solution : type_of% @OMA.S_mo_258512.main := by
  intro K _ n m s R pairs hm hR
  constructor
  · rintro ⟨hn, hs⟩
    have hP := covered_of_nilpotent hm hR hn
    exact ⟨hP, fits_of_socle hm hP hR hs⟩
  · rintro ⟨hP, hf⟩
    exact ⟨nilpotent_of_covered hP, socle_of_fits hP hf⟩
