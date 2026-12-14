import OMAStatements.S_mo_327415

/- Crux.
For every natural number r, let W be the free ZMod 2 module on words
Fin r → Option Bool. Let D send each word to the sum over positions
containing some true of the word with that position changed to some false.
Let Q retain each word with at least one nonempty position and kill the
all-none word. There exists a linear map h : W →ₗ[ZMod 2] W such that
for every z : W, D (h z) + h (D z) = Q z and Q (h z) = h z.
-/

open CategoryTheory TensorProduct DirectSum Representation
open scoped BigOperators

namespace OMA.Mo327415

open OMA.S_mo_327415

noncomputable section
universe u v
variable {r : ℕ}

abbrev Word (r : ℕ) := Fin r → Option Bool
abbrev Words (r : ℕ) := Word r →₀ K

def letter (w : Word r) : Words r := Finsupp.single w 1

def support (w : Word r) : Finset (Fin r) := Finset.univ.filter fun i => w i ≠ none

theorem support_update (w : Word r) (i : Fin r) (b : Bool) (hi : w i ≠ none) :
    support (Function.update w i (some b)) = support w := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [support, hi]
  · simp [support, Function.update_of_ne hj]

def lowerAt (i : Fin r) (w : Word r) : Words r :=
  if w i = some true then letter (Function.update w i (some false)) else 0

def lower (w : Word r) : Words r := ∑ i, lowerAt i w

def raiseAt (i : Fin r) (w : Word r) : Words r :=
  if w i = some false then letter (Function.update w i (some true)) else 0

-- The first occupied position gives a contraction on each nonempty support.
def raise (w : Word r) : Words r :=
  if h : (support w).Nonempty then raiseAt ((support w).min' h) w else 0

def keep (w : Word r) : Words r :=
  if (support w).Nonempty then letter w else 0

def D : Words r →ₗ[K] Words r := Finsupp.linearCombination K lower
def U : Words r →ₗ[K] Words r := Finsupp.linearCombination K raise
def Q : Words r →ₗ[K] Words r := Finsupp.linearCombination K keep

theorem comb_letter {M : Type*} [AddCommGroup M] [Module K M]
    (f : Word r → M) (w : Word r) : Finsupp.linearCombination K f (letter w) = f w := by
  simp [letter]

theorem D_letter (w : Word r) : D (letter w) = lower w := comb_letter _ _
theorem U_letter (w : Word r) : U (letter w) = raise w := comb_letter _ _
theorem Q_letter (w : Word r) : Q (letter w) = keep w := comb_letter _ _

theorem word_ext {M : Type*} [AddCommGroup M] [Module K M]
    {f g : Words r →ₗ[K] M} (h : ∀ w, f (letter w) = g (letter w)) : f = g := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  exact h w

theorem raise_update (w : Word r) (i j : Fin r) (b : Bool)
    (hi : w i ≠ none) (hn : (support w).Nonempty) (hj : j = (support w).min' hn) :
    raise (Function.update w i (some b)) = raiseAt j (Function.update w i (some b)) := by
  have he := support_update w i b hi
  subst j
  simp [raise, he, hn]

theorem two_add {M : Type*} [AddCommGroup M] [Module K M] (a : M) : a + a = 0 := by
  rw [← two_smul K]
  have h : (2 : K) = 0 := by decide
  rw [h, zero_smul]

theorem lower_raise (w : Word r) : D (raise w) + U (lower w) = keep w := by
  classical
  by_cases hn : (support w).Nonempty
  · let j := (support w).min' hn
    have hj : w j ≠ none := by
      have hm := Finset.min'_mem (support w) hn
      simpa [j, support] using hm
    have hsplit (f : Fin r → Words r) :
        (∑ i, f i) = (∑ i ∈ Finset.univ.erase j, f i) + f j := by
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
    have hU (i : Fin r) :
        U (lowerAt i w) =
          if w i = some true then raiseAt j (Function.update w i (some false)) else 0 := by
      by_cases hi : w i = some true
      · simp only [lowerAt, if_pos hi, U_letter]
        exact raise_update w i j false (by simp [hi]) hn rfl
      · simp [lowerAt, hi]
    cases hw : w j with
    | none => exact (hj hw).elim
    | some b =>
      cases b
      · have hoff (i : Fin r) (hi : i ∈ Finset.univ.erase j) :
            lowerAt i (Function.update w j (some true)) = U (lowerAt i w) := by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [hU i]
          simp only [lowerAt, Function.update_of_ne hij]
          split
          · simp only [raiseAt, Function.update_of_ne hij.symm, hw, if_pos rfl]
            rw [Function.update_comm hij]
            simp
          · rfl
        have hr : raise w = letter (Function.update w j (some true)) := by
          simp [raise, hn, ← show j = (support w).min' hn from rfl, raiseAt, hw]
        have hk : keep w = letter w := by simp [keep, hn]
        rw [hr, D_letter, hk]
        simp only [lower, map_sum]
        rw [hsplit (fun i => lowerAt i (Function.update w j (some true))),
          hsplit (fun i => U (lowerAt i w))]
        rw [Finset.sum_congr rfl hoff]
        have ha : lowerAt j (Function.update w j (some true)) = letter w := by
          have he : Function.update w j (some false) = w := by rw [← hw, Function.update_eq_self]
          simp [lowerAt, Function.update_idem, he]
        have hb : U (lowerAt j w) = 0 := by simp [lowerAt, hw]
        rw [ha, hb, add_zero, add_right_comm, two_add, zero_add]
      · have hoff (i : Fin r) (hi : i ∈ Finset.univ.erase j) : U (lowerAt i w) = 0 := by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [hU i]
          simp [raiseAt, Function.update_of_ne hij.symm, hw]
        have hr : raise w = 0 := by
          simp [raise, hn, ← show j = (support w).min' hn from rfl, raiseAt, hw]
        have hk : keep w = letter w := by simp [keep, hn]
        rw [hr, map_zero, zero_add, hk]
        simp only [lower, map_sum]
        rw [hsplit (fun i => U (lowerAt i w)), Finset.sum_eq_zero hoff, zero_add, hU]
        have he : Function.update w j (some true) = w := by rw [← hw, Function.update_eq_self]
        simp [hw, raiseAt, Function.update_idem, he]
  · have hz (i : Fin r) : w i = none := by
      by_contra hi
      exact hn ⟨i, by simp [support, hi]⟩
    simp [raise, keep, hn, lower, lowerAt, hz]

theorem contraction : (D (r := r)).comp U + U.comp D = Q := by
  apply word_ext
  intro w
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, D_letter, U_letter, Q_letter]
    using lower_raise w

theorem keep_raise : (Q (r := r)).comp U = U := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply, U_letter]
  unfold raise
  split
  next hn =>
    unfold raiseAt
    split
    next he =>
      rw [Q_letter]
      have hu := support_update w ((support w).min' hn) true (by simp [he])
      simp [keep, hu, hn]
    next => simp
  next => simp

abbrev Perm (r : ℕ) := Equiv.Perm (Fin r)

def shift (g : Perm r) (w : Word r) : Word r := fun i => w (g.symm i)

def act (g : Perm r) : Words r →ₗ[K] Words r :=
  Finsupp.linearCombination K fun w => letter (shift g w)

theorem act_letter (g : Perm r) (w : Word r) :
    act g (letter w) = letter (shift g w) := comb_letter _ _

def wordRep (r : ℕ) : Representation K (Perm r) (Words r) where
  toFun := act
  map_one' := by
    apply word_ext
    intro w
    rw [act_letter]
    rfl
  map_mul' g h := by
    apply word_ext
    intro w
    simp only [Module.End.mul_apply, act_letter]
    rfl

theorem wordRep_letter (g : Perm r) (w : Word r) :
    wordRep r g (letter w) = letter (shift g w) := act_letter _ _

theorem shift_update (g : Perm r) (w : Word r) (i : Fin r) (b : Option Bool) :
    shift g (Function.update w i b) = Function.update (shift g w) (g i) b := by
  funext j
  by_cases he : j = g i
  · subst j
    simp [shift]
  · have he' : g.symm j ≠ i := fun h => he (by simpa using congrArg g h)
    simp [shift, Function.update_of_ne he, Function.update_of_ne he']

def wordD (r : ℕ) : (wordRep r).IntertwiningMap (wordRep r) where
  toLinearMap := D
  isIntertwining' g := by
    apply word_ext
    intro w
    simp only [LinearMap.comp_apply, wordRep_letter, D_letter, lower, map_sum]
    refine Fintype.sum_equiv g.symm _ _ fun i => ?_
    by_cases hi : w (g.symm i) = some true
    · simp [lowerAt, shift, hi, wordRep_letter, shift_update]
    · simp [lowerAt, shift, hi]

theorem support_shift (g : Perm r) (w : Word r) :
    (support (shift g w)).Nonempty ↔ (support w).Nonempty := by
  constructor
  · rintro ⟨i, hi⟩
    have he : shift g w i ≠ none := (Finset.mem_filter.mp hi).2
    exact ⟨g.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  · rintro ⟨i, hi⟩
    refine ⟨g i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change w (g.symm (g i)) ≠ none
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hi).2

def wordQ (r : ℕ) : (wordRep r).IntertwiningMap (wordRep r) where
  toLinearMap := Q
  isIntertwining' g := by
    apply word_ext
    intro w
    simp only [LinearMap.comp_apply, wordRep_letter, Q_letter, keep, support_shift]
    split <;> simp [wordRep_letter]

def emptyWord (r : ℕ) : Word r := fun _ => none

def choiceWord (f : Fin r → Bool) : Word r := fun i => if f i then some false else none

def diagonal (r : ℕ) : Words r :=
  ∑ f ∈ Finset.univ.erase (fun _ : Fin r => false), letter (choiceWord f)

theorem diagonal_eq (r : ℕ) :
    diagonal r + letter (emptyWord r) = ∑ f : Fin r → Bool, letter (choiceWord f) := by
  unfold diagonal
  have h : choiceWord (fun _ : Fin r => false) = emptyWord r := by
    funext i
    rfl
  rw [← h]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

theorem D_diagonal (r : ℕ) : wordD r (diagonal r) = 0 := by
  change D (diagonal r) = 0
  simp only [diagonal, map_sum, D_letter, lower]
  apply Finset.sum_eq_zero
  intro f _
  apply Finset.sum_eq_zero
  intro i _
  cases hf : f i <;> simp [lowerAt, choiceWord, hf]

theorem Q_diagonal (r : ℕ) : wordQ r (diagonal r) = diagonal r := by
  change Q (diagonal r) = diagonal r
  simp only [diagonal, map_sum, Q_letter]
  apply Finset.sum_congr rfl
  intro f hf
  have hn : (support (choiceWord f)).Nonempty := by
    by_contra hz
    apply (Finset.mem_erase.mp hf).1
    funext i
    cases he : f i
    · rfl
    · exact False.elim (hz ⟨i, by simp [support, choiceWord, he]⟩)
  simp [keep, hn]

theorem wordRep_diagonal (g : Perm r) : wordRep r g (diagonal r) = diagonal r := by
  have he : wordRep r g (∑ f : Fin r → Bool, letter (choiceWord f)) =
      ∑ f : Fin r → Bool, letter (choiceWord f) := by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr g (Equiv.refl Bool)) _ _ ?_
    intro f
    rw [wordRep_letter]
    rfl
  rw [← diagonal_eq, map_add, wordRep_letter] at he
  exact add_right_cancel he

section Interpret

variable {V : Type*} [AddCommGroup V] [Module K V]

def value (a c b : V) : Option Bool → V
  | none => a
  | some false => c
  | some true => b

def interpret (a c b : V) : Words r →ₗ[K] ⨂[K] _ : Fin r, V :=
  Finsupp.linearCombination K fun w => PiTensorProduct.tprod K fun i => value a c b (w i)

theorem interpret_letter (a c b : V) (w : Word r) :
    interpret a c b (letter w) = PiTensorProduct.tprod K (fun i => value a c b (w i)) :=
  comb_letter _ _

def interpretRep (a c b : V) : (wordRep r).IntertwiningMap (permRep r V) where
  toLinearMap := interpret a c b
  isIntertwining' g := by
    apply word_ext
    intro w
    simp only [LinearMap.comp_apply, wordRep_letter, interpret_letter]
    change _ = PiTensorProduct.reindex K (fun _ : Fin r => V) g
      (PiTensorProduct.tprod K fun i => value a c b (w i))
    rw [PiTensorProduct.reindex_tprod]
    rfl

theorem interpret_D (a c b : V) (d : V →ₗ[K] V)
    (ha : d a = 0) (hc : d c = 0) (hb : d b = c) :
    (powDiff r d).comp (interpret a c b) = (interpret a c b).comp D := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply, interpret_letter, powDiff, LinearMap.sum_apply,
    PiTensorProduct.map_tprod, D_letter, lower, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hleft :
      (fun j => Function.update (fun _ : Fin r => LinearMap.id) i d j (value a c b (w j))) =
        Function.update (fun j => value a c b (w j)) i (d (value a c b (w i))) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  rw [hleft]
  cases he : w i with
  | none =>
      simp only [he, value, ha, lowerAt, reduceCtorEq, if_false, map_zero]
      exact (PiTensorProduct.tprod K).map_coord_zero i (by simp)
  | some f =>
      cases f
      · simp only [he, value, hc, lowerAt, Option.some.injEq, Bool.false_eq_true, if_false, map_zero]
        exact (PiTensorProduct.tprod K).map_coord_zero i (by simp)
      · simp only [he, value, hb, lowerAt, if_true, interpret_letter]
        congr 1
        funext j
        by_cases hj : j = i
        · subst j
          simp [value]
        · simp [Function.update_of_ne hj]

theorem interpret_diagonal (a c b : V) :
    interpret a c b (diagonal r) =
      (PiTensorProduct.tprod K fun _ : Fin r => a) +
      (PiTensorProduct.tprod K fun _ : Fin r => a + c) := by
  have he := congrArg (interpret a c b) (diagonal_eq r)
  simp only [map_add, map_sum, interpret_letter] at he
  have hl : (∑ k : Bool, if k then c else a) = a + c := by simp [Fintype.sum_bool, add_comm]
  have hs := (PiTensorProduct.tprod K (s := fun _ : Fin r => V)).map_sum
    (fun (_ : Fin r) (k : Bool) => if k then c else a)
  simp only [hl] at hs
  have hsum (f : Fin r → Bool) (i : Fin r) :
      value a c b (choiceWord f i) = if f i then c else a := by
    cases hf : f i <;> simp [choiceWord, hf, value]
  simp only [hsum] at he
  rw [← hs] at he
  change interpret a c b (diagonal r) + (PiTensorProduct.tprod K fun _ : Fin r => a) =
    (PiTensorProduct.tprod K fun _ : Fin r => a + c) at he
  calc
    _ = (interpret a c b (diagonal r) + (PiTensorProduct.tprod K fun _ : Fin r => a)) +
        (PiTensorProduct.tprod K fun _ : Fin r => a) := by rw [add_assoc, two_add, add_zero]
    _ = _ := by rw [he, add_comm]

end Interpret

section Coinvariants

variable {k : Type*} [CommRing k]

variable {G : Type*} [Group G]
variable {V V' W W' : Type*}
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
variable [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
variable {R : Representation k G V} {R' : Representation k G V'}
variable {S : Representation k G W} {S' : Representation k G W'}

def tensorMap (f : R.IntertwiningMap R') (g : S.IntertwiningMap S') :
    (R.tprod S).Coinvariants →ₗ[k] (R'.tprod S').Coinvariants :=
  Coinvariants.map _ _ (f.tensor g)

theorem tensorMap_mk (f : R.IntertwiningMap R') (g : S.IntertwiningMap S') (x : V) (y : W) :
    tensorMap f g (Coinvariants.mk _ (x ⊗ₜ[k] y)) =
      Coinvariants.mk _ (f x ⊗ₜ[k] g y) := rfl

theorem tensorCoinv_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (R.tprod S).Coinvariants →ₗ[k] M}
    (he : ∀ x y, f (Coinvariants.mk _ (x ⊗ₜ[k] y)) =
      g (Coinvariants.mk _ (x ⊗ₜ[k] y))) : f = g := by
  apply Coinvariants.hom_ext
  apply _root_.TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact he x y

def coinvEquiv (e : R.Equiv R') : R.Coinvariants ≃ₗ[k] R'.Coinvariants :=
  LinearEquiv.ofLinearMap (Coinvariants.map _ _ e.toIntertwiningMap)
    (Coinvariants.map _ _ e.symm.toIntertwiningMap)
    (by apply Coinvariants.hom_ext; ext x; simp)
    (by apply Coinvariants.hom_ext; ext x; simp)

theorem coinvEquiv_mk (e : R.Equiv R') (x : V) :
    coinvEquiv e (Coinvariants.mk _ x) = Coinvariants.mk _ (e x) := rfl

def distribute (S : Representation k G W) (T : Representation k G V)
    (α : Type*) [DecidableEq α] :
    (S.tprod (T.finsupp α)).Equiv ((S.tprod T).finsupp α) :=
  .mk (TensorProduct.finsuppRight k k W V α) fun g => by
    ext
    simp [TensorProduct.finsuppRight_apply_tmul]

theorem distribute_symm_single (S : Representation k G W) (T : Representation k G V)
    {α : Type*} [DecidableEq α] (i : α) (x : W) (y : V) :
    (distribute S T α).symm (Finsupp.single i (x ⊗ₜ[k] y)) = x ⊗ₜ[k] Finsupp.single i y :=
  TensorProduct.finsuppRight_symm_apply_single i x y

-- Freeness identifies this piece of the coinvariants with a direct sum of copies of W.
def freeCoordinates (S : Representation k G W) (α : Type*) :
    (α →₀ W) ≃ₗ[k] ((Rep.free k G α).ρ.tprod S).Coinvariants := by
  classical
  let T := Representation.leftRegular k G
  exact Finsupp.lcongr (Equiv.refl α) (coinvariantsTprodLeftRegularLEquiv S).symm ≪≫ₗ
    (coinvariantsFinsuppLEquiv (S.tprod T) α).symm ≪≫ₗ
    coinvEquiv (distribute S T α).symm ≪≫ₗ
    coinvEquiv (Representation.TensorProduct.comm S (Rep.free k G α).ρ)

theorem freeCoordinates_single (S : Representation k G W) {α : Type*} (i : α) (x : W) :
    freeCoordinates S α (Finsupp.single i x) =
      Coinvariants.mk _ (Finsupp.single i (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k] x) := by
  classical
  simp [freeCoordinates, coinvEquiv_mk, distribute_symm_single]

theorem freeCoordinates_comm (S : Representation k G W) (α : Type*)
    (d : S.IntertwiningMap S) (x : α →₀ W) :
    tensorMap (IntertwiningMap.id _) d (freeCoordinates S α x) =
      freeCoordinates S α (Finsupp.mapRange.linearMap d.toLinearMap x) := by
  let c := (freeCoordinates S α).toLinearMap
  have he : (tensorMap (IntertwiningMap.id _) d).comp c =
      c.comp (Finsupp.mapRange.linearMap d.toLinearMap) := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext
    intro y
    change tensorMap (IntertwiningMap.id _) d (freeCoordinates S α (Finsupp.single i y)) =
      freeCoordinates S α (Finsupp.mapRange.linearMap d.toLinearMap (Finsupp.single i y))
    have hsingle : Finsupp.mapRange.linearMap d.toLinearMap (Finsupp.single i y) =
        Finsupp.single i (d y) := by simp
    rw [hsingle, freeCoordinates_single S i y, freeCoordinates_single S i (d y)]
    rfl
  exact LinearMap.congr_fun he x

theorem free_boundary (S : Representation k G W) (d q : S.IntertwiningMap S)
    (h : W →ₗ[k] W) (hc : ∀ x, d (h x) + h (d x) = q x) (hq : ∀ x, q (h x) = h x)
    (R : Rep k G) {α : Type*} (e : R ≅ Rep.free k G α)
    (z : (R.ρ.tprod S).Coinvariants)
    (hz : tensorMap (IntertwiningMap.id R.ρ) d z = 0)
    (hqz : tensorMap (IntertwiningMap.id R.ρ) q z = z) :
    ∃ y : (R.ρ.tprod S).Coinvariants,
      tensorMap (IntertwiningMap.id R.ρ) d y = z ∧
      tensorMap (IntertwiningMap.id R.ρ) q y = y := by
  let fw := tensorMap e.hom.hom (IntertwiningMap.id S)
  let bw := tensorMap e.inv.hom (IntertwiningMap.id S)
  let c := freeCoordinates S α
  have comm {T T' : Rep k G} (f : T ⟶ T') (l : S.IntertwiningMap S)
      (x : (T.ρ.tprod S).Coinvariants) :
      tensorMap f.hom (IntertwiningMap.id S) (tensorMap (IntertwiningMap.id T.ρ) l x) =
        tensorMap (IntertwiningMap.id T'.ρ) l (tensorMap f.hom (IntertwiningMap.id S) x) := by
    have he : (tensorMap f.hom (IntertwiningMap.id S)).comp
          (tensorMap (IntertwiningMap.id T.ρ) l) =
        (tensorMap (IntertwiningMap.id T'.ρ) l).comp
          (tensorMap f.hom (IntertwiningMap.id S)) := by
      apply tensorCoinv_ext
      intros
      simp [tensorMap_mk]
    exact LinearMap.congr_fun he x
  have back : bw (fw z) = z := by
    have he : bw.comp fw = LinearMap.id := by
      apply tensorCoinv_ext
      intros
      simp [bw, fw, tensorMap_mk, Rep.inv_hom_apply]
    exact LinearMap.congr_fun he z
  let x := c.symm (fw z)
  have hx : c x = fw z := c.apply_symm_apply _
  have hdx : Finsupp.mapRange.linearMap d.toLinearMap x = 0 := by
    apply c.injective
    rw [← freeCoordinates_comm, hx, ← comm e.hom, hz]
    simp
  have hqx : Finsupp.mapRange.linearMap q.toLinearMap x = x := by
    apply c.injective
    rw [← freeCoordinates_comm, hx, ← comm e.hom, hqz]
  let y := Finsupp.mapRange.linearMap h x
  have hdy : Finsupp.mapRange.linearMap d.toLinearMap y = x := by
    ext i
    have hd : d (x i) = 0 := DFunLike.congr_fun hdx i
    have hq' : q (x i) = x i := DFunLike.congr_fun hqx i
    change d (h (x i)) = x i
    simpa [hd, hq'] using hc (x i)
  have hqy : Finsupp.mapRange.linearMap q.toLinearMap y = y := by
    ext i
    exact hq (x i)
  refine ⟨bw (c y), ?_, ?_⟩
  · rw [← comm e.inv, freeCoordinates_comm, hdy, hx, back]
  · rw [← comm e.inv, freeCoordinates_comm, hqy]

end Coinvariants

section Total

abbrev Family (r : ℕ) := ChainComplex (Rep.{v} K (Perm r)) ℕ
abbrev Arg := ChainComplex (ModuleCat.{u} K) ℕ

variable (F : Family.{v} r) (A : Arg.{u})

abbrev Piece (p : ℕ) := ((F.X p).ρ.tprod (wordRep r)).Coinvariants

def vertical (p : ℕ) : Piece F p →ₗ[K] Piece F p :=
  tensorMap (IntertwiningMap.id _) (wordD r)

def retain (p : ℕ) : Piece F p →ₗ[K] Piece F p :=
  tensorMap (IntertwiningMap.id _) (wordQ r)

def horizontal (p q : ℕ) : Piece F p →ₗ[K] Piece F q :=
  tensorMap (F.d p q).hom (IntertwiningMap.id _)

theorem vertical_mk (p : ℕ) (x : F.X p) (y : Words r) :
    vertical F p (Coinvariants.mk _ (x ⊗ₜ[K] y)) = Coinvariants.mk _ (x ⊗ₜ[K] D y) := rfl

theorem retain_mk (p : ℕ) (x : F.X p) (y : Words r) :
    retain F p (Coinvariants.mk _ (x ⊗ₜ[K] y)) = Coinvariants.mk _ (x ⊗ₜ[K] Q y) := rfl

theorem horizontal_mk (p q : ℕ) (x : F.X p) (y : Words r) :
    horizontal F p q (Coinvariants.mk _ (x ⊗ₜ[K] y)) =
      Coinvariants.mk _ ((F.d p q).hom x ⊗ₜ[K] y) := rfl

theorem horizontal_vertical (p q : ℕ) (z : Piece F p) :
    vertical F q (horizontal F p q z) = horizontal F p q (vertical F p z) := by
  have he : (vertical F q).comp (horizontal F p q) =
      (horizontal F p q).comp (vertical F p) := by
    apply tensorCoinv_ext
    intros
    simp only [LinearMap.comp_apply, vertical_mk, horizontal_mk]
  exact LinearMap.congr_fun he z

theorem horizontal_retain (p q : ℕ) (z : Piece F p) :
    retain F q (horizontal F p q z) = horizontal F p q (retain F p z) := by
  have he : (retain F q).comp (horizontal F p q) =
      (horizontal F p q).comp (retain F p) := by
    apply tensorCoinv_ext
    intros
    simp only [LinearMap.comp_apply, retain_mk, horizontal_mk]
  exact LinearMap.congr_fun he z

theorem horizontal_square (p q t : ℕ) (z : Piece F p) :
    horizontal F q t (horizontal F p q z) = 0 := by
  have he : (horizontal F q t).comp (horizontal F p q) = 0 := by
    apply tensorCoinv_ext
    intro x y
    have hd : (F.d q t).hom ((F.d p q).hom x) = 0 := by
      have hh := congrArg (fun f : F.X p ⟶ F.X t => f.hom x) (F.d_comp_d p q t)
      exact hh
    simp [horizontal_mk, hd]
  exact LinearMap.congr_fun he z

def firstIncl (p : ℕ) :
    (F.X p).ρ.IntertwiningMap (Representation.directSum fun i => (F.X i).ρ) where
  toLinearMap := DirectSum.lof K ℕ (fun i => F.X i) p
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    simp

abbrev AV := ⨁ n, A.X n

abbrev aIncl (n : ℕ) : A.X n →ₗ[K] AV A :=
  DirectSum.lof K ℕ (fun i => A.X i) n

def aDiff : AV A →ₗ[K] AV A :=
  sumDiff (fun i => A.X i) fun i => (A.d (i + 1) i).hom

def fDiff : (⨁ p, F.X p) →ₗ[K] ⨁ p, F.X p :=
  sumDiff (fun i => F.X i) fun i => (F.d (i + 1) i).hom.toLinearMap

theorem aDiff_incl_cycle (n : ℕ) (x : A.X n) (hx : ∀ q, (A.d n q).hom x = 0) :
    aDiff A (aIncl A n x) = 0 := by
  cases n <;> simp [aDiff, sumDiff, hx]

theorem aDiff_incl_succ (n : ℕ) (x : A.X (n + 1)) :
    aDiff A (aIncl A (n + 1) x) = aIncl A n ((A.d (n + 1) n).hom x) := by
  simp [aDiff, sumDiff]

variable (a c b : AV A)

def inclusion (p : ℕ) : Piece F p →ₗ[K] balanced F A :=
  tensorMap (firstIncl F p) (interpretRep a c b)

theorem inclusion_mk (p : ℕ) (x : F.X p) (y : Words r) :
    inclusion F A a c b p (Coinvariants.mk _ (x ⊗ₜ[K] y)) =
      Coinvariants.mk _ (DirectSum.lof K ℕ (fun i => F.X i) p x ⊗ₜ[K] interpret a c b y) := rfl

def horizontalIncl : (p : ℕ) → Piece F p →ₗ[K] balanced F A
  | 0 => 0
  | q + 1 => (inclusion F A a c b q).comp (horizontal F (q + 1) q)

theorem horizontalIncl_mk (p : ℕ) (x : F.X p) (y : Words r) :
    horizontalIncl F A a c b p (Coinvariants.mk _ (x ⊗ₜ[K] y)) =
      Coinvariants.mk _ (fDiff F (DirectSum.lof K ℕ (fun i => F.X i) p x) ⊗ₜ[K]
        interpret a c b y) := by
  cases p <;> simp [horizontalIncl, fDiff, sumDiff, horizontal_mk, inclusion_mk]

theorem diff_inclusion (ha : aDiff A a = 0) (hc : aDiff A c = 0) (hb : aDiff A b = c)
    (p : ℕ) (z : Piece F p) :
    balancedDiff F A (inclusion F A a c b p z) =
      inclusion F A a c b p (vertical F p z) + horizontalIncl F A a c b p z := by
  have he : (balancedDiff F A).comp (inclusion F A a c b p) =
      (inclusion F A a c b p).comp (vertical F p) + horizontalIncl F A a c b p := by
    apply tensorCoinv_ext
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, inclusion_mk,
      vertical_mk, horizontalIncl_mk, balancedDiff, Coinvariants.map_mk]
    change Coinvariants.mk _ (preDiff F A (_ ⊗ₜ[K] _)) = _
    have hv := LinearMap.congr_fun (interpret_D a c b (aDiff A) ha hc hb) y
    change powDiff r (aDiff A) (interpret a c b y) = interpret a c b (D y) at hv
    simp only [preDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add]
    let fx := DirectSum.lof K ℕ (fun i => F.X i) p x
    change Coinvariants.mk _ (fDiff F fx ⊗ₜ[K] interpret a c b y) +
      Coinvariants.mk _ (fx ⊗ₜ[K] powDiff r (aDiff A) (interpret a c b y)) = _
    rw [hv]
    exact add_comm _ _
  exact LinearMap.congr_fun he z

-- A vertical primitive contributes a correction one F-degree lower.
theorem fill_piece
    (hfree : ∀ p, ∃ α : Type v, Nonempty (F.X p ≅ Rep.free K (Perm r) α))
    (ha : aDiff A a = 0) (hc : aDiff A c = 0) (hb : aDiff A b = c)
    (p : ℕ) (z : Piece F p)
    (hz : vertical F p z = 0) (hq : retain F p z = z)
    (hh : ∀ q, horizontal F p q z = 0) :
    ∃ w : balanced F A, balancedDiff F A w = inclusion F A a c b p z := by
  have lift (i : ℕ) (x : Piece F i) (hd : vertical F i x = 0) (hx : retain F i x = x) :
      ∃ y : Piece F i, vertical F i y = x ∧ retain F i y = y := by
    obtain ⟨α, ⟨e⟩⟩ := hfree i
    exact free_boundary (wordRep r) (wordD r) (wordQ r) U
      (fun y => LinearMap.congr_fun contraction y)
      (fun y => LinearMap.congr_fun keep_raise y) (F.X i) e x hd hx
  induction p with
  | zero =>
      obtain ⟨y, hy, _⟩ := lift 0 z hz hq
      refine ⟨inclusion F A a c b 0 y, ?_⟩
      rw [diff_inclusion F A a c b ha hc hb, hy]
      simp [horizontalIncl]
  | succ p ih =>
      obtain ⟨y, hy, hyq⟩ := lift (p + 1) z hz hq
      let z' := horizontal F (p + 1) p y
      have hv : vertical F p z' = 0 := by
        dsimp [z']
        rw [horizontal_vertical, hy, hh]
      have hr : retain F p z' = z' := by
        dsimp [z']
        rw [horizontal_retain, hyq]
      have hs (j : ℕ) : horizontal F p j z' = 0 := horizontal_square F (p + 1) p j y
      obtain ⟨w, hw⟩ := ih z' hv hr hs
      refine ⟨inclusion F A a c b (p + 1) y + w, ?_⟩
      rw [map_add, diff_inclusion F A a c b ha hc hb, hy, hw]
      change inclusion F A a c b (p + 1) z + inclusion F A a c b p z' +
        inclusion F A a c b p z' = _
      rw [add_assoc, two_add, add_zero]

def diagonalLift (p : ℕ) : (F.X p).ρ.Coinvariants →ₗ[K] Piece F p :=
  Coinvariants.lift _ (Coinvariants.mk _ ∘ₗ (TensorProduct.mk K (F.X p) (Words r)).flip (diagonal r))
    fun g => by
      apply LinearMap.ext
      intro x
      change Coinvariants.mk _ ((F.X p).ρ g x ⊗ₜ[K] diagonal r) =
        Coinvariants.mk _ (x ⊗ₜ[K] diagonal r)
      have he : ((F.X p).ρ.tprod (wordRep r)) g (x ⊗ₜ[K] diagonal r) =
          (F.X p).ρ g x ⊗ₜ[K] diagonal r := by
        rw [Representation.tprod_apply, TensorProduct.map_tmul, wordRep_diagonal]
      rw [← he, Coinvariants.mk_self_apply]

theorem diagonalLift_mk (p : ℕ) (x : F.X p) :
    diagonalLift F p (Coinvariants.mk _ x) = Coinvariants.mk _ (x ⊗ₜ[K] diagonal r) := rfl

theorem mainProof
    (hfree : ∀ p, ∃ α : Type v, Nonempty (F.X p ≅ Rep.free K (Perm r) α))
    (p n : ℕ) (x : F.X p)
    (hx : ∀ q, Coinvariants.mk (F.X q).ρ ((F.d p q).hom x) = 0)
    (a a' : A.X n) (ha : ∀ q, (A.d n q).hom a = 0)
    (ha' : ∀ q, (A.d n q).hom a' = 0)
    (h : ∃ b : A.X (n + 1), (A.d (n + 1) n).hom b = a + a') :
    ∃ w : balanced F A, balancedDiff F A w = Φ F A x a + Φ F A x a' := by
  obtain ⟨b, hb⟩ := h
  let a₀ := aIncl A n a
  let c₀ := aIncl A n (a + a')
  let b₀ := aIncl A (n + 1) b
  have ha₀ : aDiff A a₀ = 0 := aDiff_incl_cycle A n a ha
  have hc₀ : aDiff A c₀ = 0 := aDiff_incl_cycle A n (a + a') fun q => by
    rw [map_add, ha q, ha' q, add_zero]
  have hb₀ : aDiff A b₀ = c₀ := by
    dsimp [b₀, c₀]
    rw [aDiff_incl_succ, hb]
  let z : Piece F p := Coinvariants.mk _ (x ⊗ₜ[K] diagonal r)
  have hz : vertical F p z = 0 := by
    change vertical F p (Coinvariants.mk _ (x ⊗ₜ[K] diagonal r)) = 0
    rw [vertical_mk, ← show wordD r (diagonal r) = D (diagonal r) from rfl,
      D_diagonal, TensorProduct.tmul_zero, map_zero]
  have hq : retain F p z = z := by
    change retain F p (Coinvariants.mk _ (x ⊗ₜ[K] diagonal r)) = _
    rw [retain_mk, ← show wordQ r (diagonal r) = Q (diagonal r) from rfl, Q_diagonal]
  have hh (q : ℕ) : horizontal F p q z = 0 := by
    change horizontal F p q (Coinvariants.mk _ (x ⊗ₜ[K] diagonal r)) = 0
    rw [horizontal_mk, ← diagonalLift_mk, hx q, map_zero]
  obtain ⟨w, hw⟩ := fill_piece F A a₀ c₀ b₀ hfree ha₀ hc₀ hb₀ p z hz hq hh
  refine ⟨w, ?_⟩
  rw [hw]
  change inclusion F A a₀ c₀ b₀ p (Coinvariants.mk _ (x ⊗ₜ[K] diagonal r)) = _
  rw [inclusion_mk, interpret_diagonal, TensorProduct.tmul_add, map_add]
  have hadd : a₀ + c₀ = aIncl A n a' := by
    dsimp [a₀, c₀]
    rw [← map_add, ← add_assoc, two_add, zero_add]
  rw [hadd]
  rfl

end Total

end
end OMA.Mo327415

theorem OMA.solution : type_of% @OMA.S_mo_327415.main := by
  intro r F hfree A p n x hx a a' ha ha' h
  exact OMA.Mo327415.mainProof F A hfree p n x hx a a' ha ha' h
