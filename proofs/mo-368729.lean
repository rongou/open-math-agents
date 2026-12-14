import OMAStatements.S_mo_368729

/-!
# A signed matrix reduction for the permutohedron graph

Pair orientations form a Boolean cube. Its Walsh characters split the adjacency
matrix into signed blocks, and permuting the pair labels conjugates any two
blocks of the same weight. The roots then give the eigenvalues with their
algebraic multiplicities. This is a concrete instance of the character method
for regular graph lifts.
-/

open scoped BigOperators Classical
noncomputable section
open OMA.S_mo_368729
namespace AdjacentSpectrum

section


def flipLabel {m u : ℕ} (h : Bits m) : Label m u → Label m u
  | .inl (p,b) => .inl (p,Bool.xor b (h p))
  | .inr r => .inr r

theorem flipLabel_twice {m u : ℕ} (h : Bits m) (a : Label m u) :
    flipLabel h (flipLabel h a) = a := by
  rcases a with ⟨p,b⟩ | r
  · cases b <;> cases e : h p <;> simp [flipLabel,e]
  · rfl

def flip {m u : ℕ} (h : Bits m) : Label m u ≃ Label m u :=
  ⟨flipLabel h,flipLabel h,flipLabel_twice h,flipLabel_twice h⟩

def oriented {m u n : ℕ} (x : Arrangement m u n) (h : Bits m) :
    Arrangement m u n := (flip h).trans x

def orient {m u n : ℕ} (x : Arrangement m u n) : Bits m :=
  fun p => decide (x (.inl (p,true)) < x (.inl (p,false)))

theorem pair_ne {m u n : ℕ} (x : Arrangement m u n) (p : Fin m) :
    x (.inl (p,false)) ≠ x (.inl (p,true)) := by simp

theorem sorted_normal {m u n : ℕ} (x : Arrangement m u n) :
    Sorted (oriented x (orient x)) := by
  intro p
  by_cases h : x (.inl (p,true)) < x (.inl (p,false))
  · simpa [oriented,flip,flipLabel,orient,h] using h
  · simpa [oriented,flip,flipLabel,orient,h] using lt_of_le_of_ne (le_of_not_gt h) (pair_ne x p)

def normal {m u n : ℕ} (x : Arrangement m u n) : Shape m u n :=
  ⟨oriented x (orient x),sorted_normal x⟩

theorem oriented_twice {m u n : ℕ} (x : Arrangement m u n) (h : Bits m) :
    oriented (oriented x h) h = x := by
  apply Equiv.ext
  intro a
  exact congrArg x (flipLabel_twice h a)

theorem orient_flipped {m u n : ℕ} (q : Shape m u n) (h : Bits m) :
    orient (oriented q.val h) = h := by
  funext p
  have hlt := q.property p
  cases e : h p <;> simp [orient,oriented,flip,flipLabel,e,hlt,not_lt_of_gt hlt]

def encode {m u n : ℕ} : Arrangement m u n ≃ Shape m u n × Bits m where
  toFun x := (normal x,orient x)
  invFun r := oriented r.1.val r.2
  left_inv x := oriented_twice x (orient x)
  right_inv := by
    rintro ⟨q,h⟩
    apply Prod.ext
    · apply Subtype.ext
      exact (show oriented (oriented q.val h) (orient (oriented q.val h)) = q.val by
        rw [orient_flipped,oriented_twice])
    · exact orient_flipped q h

end

section


def combine {m : ℕ} (h k : Bits m) : Bits m := fun i => Bool.xor (h i) (k i)

def bitSign (a b : Bool) : ℂ := if a && b then -1 else 1

def character {m : ℕ} (s h : Bits m) : ℂ := ∏ i, bitSign (s i) (h i)

theorem character_add {m : ℕ} (s h k : Bits m) :
    character s (combine h k) = character s h * character s k := by
  rw [character,character,character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold combine
  cases s i <;> cases h i <;> cases k i <;> norm_num [bitSign]

theorem character_symm {m : ℕ} (s h : Bits m) : character s h = character h s := by
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> cases h i <;> rfl

theorem bit_orthogonal (a b : Bool) :
    ∑ c : Bool, bitSign a c * bitSign b c = (if a=b then 2 else 0) := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool,bitSign]

theorem orthogonal {m : ℕ} (s t : Bits m) :
    ∑ h : Bits m, character s h * character t h = (if s=t then (2:ℂ)^m else 0) := by
  classical
  simp only [character,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => bitSign (s i) c * bitSign (t i) c)]
  simp only [bit_orthogonal]
  by_cases h : s=t
  · subst t
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end

section


def shapeStep {m u n : ℕ} (q : Shape m u n) (i : Fin (n-1)) : Shape m u n :=
  normal (step q.val i)

def delta {m u n : ℕ} (q : Shape m u n) (i : Fin (n-1)) : Bits m :=
  orient (step q.val i)

theorem oriented_combine {m u n : ℕ} (x : Arrangement m u n) (h k : Bits m) :
    oriented (oriented x h) k = oriented x (combine h k) := by
  apply Equiv.ext
  rintro (⟨p,b⟩|r)
  · cases e : h p <;> cases f : k p <;> cases b <;> simp [oriented,flip,flipLabel,combine,e,f]
  · rfl

theorem step_encoded {m u n : ℕ} (q : Shape m u n) (h : Bits m) (i : Fin (n-1)) :
    encode (step (oriented q.val h) i) = (shapeStep q i,combine (delta q i) h) := by
  apply encode.symm.injective
  rw [Equiv.symm_apply_apply]
  change oriented (step q.val i) h = oriented (shapeStep q i).val (combine (delta q i) h)
  rw [← oriented_combine]
  have hx := encode.left_inv (step q.val i)
  exact congrArg (fun x => oriented x h) hx.symm

theorem adjacent_reverses {n : ℕ} (i : Fin (n-1)) {a b : Fin n} (h : a < b) :
    adjacent n i b < adjacent n i a ↔ a = leftPos n i ∧ b = rightPos n i := by
  have hl : (leftPos n i).val=i.val := rfl
  have hr : (rightPos n i).val=i.val+1 := rfl
  simp only [adjacent,Equiv.swap_apply_def]
  split_ifs <;> omega

theorem delta_eq {m u n : ℕ} (q : Shape m u n) (i : Fin (n-1)) (p : Fin m) :
    delta q i p = decide (q.val (.inl (p,false)) = leftPos n i ∧
      q.val (.inl (p,true)) = rightPos n i) := by
  unfold delta orient step
  simp only [Equiv.trans_apply,adjacent_reverses i (q.property p)]

end

section
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {m : ℕ}

def fourier (X : Type*) [DecidableEq X] (m : ℕ) : Matrix (X × Bits m) (X × Bits m) ℂ :=
  Matrix.of fun a b => if a.1=b.1 then character a.2 b.2 else 0

theorem fourier_square :
    fourier X m * fourier X m = (2:ℂ)^m • (1 : Matrix (X × Bits m) (X × Bits m) ℂ) := by
  ext ⟨q,h⟩ ⟨r,s⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,fourier,Matrix.of_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul]
  simp_rw [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases eq : q=r
  · subst r
    simp only [if_true,Prod.mk.injEq,true_and]
    simpa only [character_symm s,orthogonal] using
      (show (∑ k, character h k * character k s) = (2:ℂ)^m * (if h=s then 1 else 0) by
        simp_rw [← character_symm s]
        rw [orthogonal]
        split_ifs <;> simp)
  · simp [eq]

def fourierUnit (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) :
    (Matrix (X × Bits m) (X × Bits m) ℂ)ˣ where
  val := fourier X m
  inv := (((2:ℂ)^m)⁻¹) • fourier X m
  val_inv := by rw [Matrix.mul_smul,fourier_square,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),one_smul]
  inv_val := by rw [Matrix.smul_mul,fourier_square,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),one_smul]

def transition {V : Type*} [DecidableEq V] (f : V → V) : Matrix V V ℂ :=
  Matrix.of fun a b => if f a=b then 1 else 0

def signedMove (qstep : X → X) (d : X → Bits m) (s : Bits m) : Matrix X X ℂ :=
  Matrix.of fun q r => if qstep q=r then character (d q) s else 0

def liftMove (qstep : X → X) (d : X → Bits m) (a : X × Bits m) : X × Bits m :=
  (qstep a.1,combine (d a.1) a.2)

theorem intertwine (qstep : X → X) (d : X → Bits m) :
    transition (liftMove qstep d) * fourier X m =
    fourier X m * Matrix.blockDiagonal (signedMove qstep d) := by
  ext ⟨q,h⟩ ⟨r,s⟩
  simp only [Matrix.mul_apply,transition,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [fourier,Matrix.of_apply,liftMove,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]
  simp_rw [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,signedMove,Matrix.of_apply]
  by_cases eq : qstep q = r
  · simp [eq,character_symm _ s,character_add,mul_comm]
  · simp [eq]

theorem charpoly_blocks (B : Bits m → Matrix X X ℂ) :
    (Matrix.blockDiagonal B).charpoly = ∏ s, (B s).charpoly := by
  unfold Matrix.charpoly
  rw [← Matrix.det_blockDiagonal]
  congr 1
  ext ⟨q,h⟩ ⟨r,s⟩
  by_cases e : h=s
  · subst s
    simp [Matrix.charmatrix,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.blockDiagonal_apply]
  · simp [Matrix.charmatrix,Matrix.scalar_apply,Matrix.blockDiagonal_apply,e]

end

section
variable {X I V : Type*} [Fintype X] [DecidableEq X] [Fintype I]
  [Fintype V] [DecidableEq V] {m : ℕ}

theorem full_reduction (e : V ≃ X × Bits m) (f : I → V → V) (g : I → X → X)
    (d : I → X → Bits m) (c : ∀ i v, e (f i v) = liftMove (g i) (d i) (e v)) :
    (∑ i, transition (f i)).charpoly = ∏ s, (∑ i, signedMove (g i) (d i) s).charpoly := by
  let A := ∑ i, transition (liftMove (g i) (d i))
  let B := Matrix.blockDiagonal (fun s => ∑ i, signedMove (g i) (d i) s)
  let U := fourierUnit X m
  have ra : Matrix.reindex e e (∑ i, transition (f i)) = A := by
    ext a b
    change (∑ i, transition (f i)) (e.symm a) (e.symm b) =
      (∑ i, transition (liftMove (g i) (d i))) a b
    simp only [Matrix.sum_apply,transition,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    have k := c i (e.symm a)
    rw [Equiv.apply_symm_apply] at k
    simp only [← k,← e.eq_symm_apply]
  have rb : B = ∑ i, Matrix.blockDiagonal (signedMove (g i) (d i)) := by
    ext ⟨q,h⟩ ⟨r,s⟩
    by_cases eq : h=s
    · subst s
      simp [B,Matrix.sum_apply]
    · simp [B,Matrix.sum_apply,Matrix.blockDiagonal_apply,eq]
  have sim : A * U.val = U.val * B := by
    rw [rb]
    change (∑ i, _) * fourier X m = fourier X m * ∑ i, _
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => intertwine (g i) (d i))
  calc
    _ = A.charpoly := by rw [← ra,Matrix.charpoly_reindex]
    _ = ((A * U.val) * (U⁻¹).val).charpoly := by simp [mul_assoc]
    _ = ((U.val * B) * (U⁻¹).val).charpoly := by rw [sim]
    _ = B.charpoly := by rw [Matrix.charpoly_mul_comm]; simp [← mul_assoc]
    _ = _ := charpoly_blocks _

end

section


theorem neighbor_inj {n : ℕ} (w : Word n) : Function.Injective (fun i => neighbor i w) := by
  intro i j h
  have hl := w.injective (Equiv.congr_fun h (leftPos n i))
  have hr := w.injective (Equiv.congr_fun h (leftPos n j))
  change adjacent n i _ = adjacent n j _ at hl hr
  simp only [adjacent,Equiv.swap_apply_left,Equiv.swap_apply_def] at hl hr
  split_ifs at hl hr <;> simp_all [leftPos,rightPos,Fin.ext_iff] <;> omega

def wordPositions {m u n : ℕ} (l : Label m u ≃ Fin n) : Word n ≃ Arrangement m u n where
  toFun w := l.trans w.symm
  invFun x := x.symm.trans l
  left_inv w := by apply Equiv.ext; intro a; simp
  right_inv x := by apply Equiv.ext; intro a; simp

theorem positions_move {m u n : ℕ} (l : Label m u ≃ Fin n) (w : Word n) (i : Fin (n-1)) :
    wordPositions l (neighbor i w) = step (wordPositions l w) i := by
  apply Equiv.ext
  intro a
  simp [wordPositions,step,neighbor,adjacent]

end

section


theorem normal_pos {m u n : ℕ} (x : Arrangement m u n) (a : Label m u) :
    (normal x).val a = canonicalPos x a := by
  rcases a with ⟨p,b⟩ | r
  · by_cases h : x (.inl (p,true)) < x (.inl (p,false))
    · cases b <;> simp [normal,oriented,orient,flip,flipLabel,canonicalPos,h,le_of_lt h]
    · cases b <;> simp [normal,oriented,orient,flip,flipLabel,canonicalPos,h,le_of_not_gt h]
  · rfl

theorem sign_at {m u n : ℕ} (s : Bits m) (q : Shape m u n) (i : Fin (n-1)) :
    character (delta q i) s = signAt s q i := by
  apply Finset.prod_congr rfl
  intro p _
  rw [delta_eq]
  by_cases e : q.val (.inl (p,false)) = leftPos n i <;>
    by_cases h : q.val (.inl (p,true)) = rightPos n i <;> cases s p <;> simp [bitSign,e,h]

theorem small_eq {m u n : ℕ} (s : Bits m) :
    smallMatrix (u:=u) (n:=n) s =
      ∑ i : Fin (n-1), signedMove (fun q => shapeStep q i) (fun q => delta q i) s := by
  ext q r
  simp only [smallMatrix,Matrix.of_apply,Matrix.sum_apply,signedMove]
  apply Finset.sum_congr rfl
  intro i _
  have eq : shapeStep q i = r ↔ ∀ a,canonicalPos (step q.val i) a = r.val a := by
    rw [Subtype.ext_iff,Equiv.ext_iff]
    simp only [shapeStep,normal_pos]
  simp [eq,sign_at]

theorem adjacency_eq (n : ℕ) : adjacency n = ∑ i : Fin (n-1), transition (neighbor i) := by
  ext w v
  simp only [adjacency,transition,Matrix.sum_apply,Matrix.of_apply]
  by_cases h : ∃ i,neighbor i w=v
  · obtain ⟨i,hi⟩ := h
    rw [if_pos ⟨i,hi⟩,Finset.sum_eq_single i,if_pos hi]
    · intro j _ ne
      exact if_neg (fun he => ne (neighbor_inj w (he.trans hi.symm)))
    · simp
  · simp [show ∀ i,neighbor i w≠v from fun i e => h ⟨i,e⟩]

theorem all_blocks {m u n : ℕ} (l : Label m u ≃ Fin n) :
    (adjacency n).charpoly = ∏ s : Bits m, (smallMatrix (u:=u) (n:=n) s).charpoly := by
  rw [adjacency_eq]
  simp_rw [small_eq]
  apply full_reduction ((wordPositions l).trans encode)
  intro i w
  rw [Equiv.trans_apply,positions_move]
  have d := encode.symm_apply_apply (wordPositions l w)
  let a := encode (wordPositions l w)
  have hd : oriented a.1.val a.2 = wordPositions l w := d
  change encode (step (wordPositions l w) i) = liftMove _ _ a
  calc
    _ = encode (step (oriented a.1.val a.2) i) := congrArg (fun x => encode (step x i)) hd.symm
    _ = _ := step_encoded _ _ _

theorem block_size {m u n : ℕ} (l : Label m u ≃ Fin n) :
    Fintype.card (Shape m u n) * 2^m = Nat.factorial n := by
  have h := Fintype.card_congr ((wordPositions l).trans encode)
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Word,Bits] using h.symm

end

section


def namePerm {m u : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Label m u) :=
  (π.prodCongr (Equiv.refl Bool)).sumCongr (Equiv.refl (Fin u))

def renameShape {m u n : ℕ} (π : Equiv.Perm (Fin m)) (q : Shape m u n) : Shape m u n :=
  ⟨(namePerm π).trans q.val,fun p => q.property (π p)⟩

theorem rename_twice {m u n : ℕ} (π : Equiv.Perm (Fin m)) (q : Shape m u n) :
    renameShape π.symm (renameShape π q) = q := by
  apply Subtype.ext
  apply Equiv.ext
  rintro (⟨p,b⟩|r) <;> simp [renameShape,namePerm]

def shapePerm {m u n : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Shape m u n) :=
  ⟨renameShape π,renameShape π.symm,rename_twice π,rename_twice π.symm⟩

theorem signAt_rename {m u n : ℕ} (π : Equiv.Perm (Fin m)) (s : Bits m)
    (q : Shape m u n) (i : Fin (n-1)) :
    signAt (s ∘ π) (renameShape π q) i = signAt s q i := by
  unfold signAt
  exact Equiv.prod_comp π (fun p => if q.val (.inl (p,false)) = leftPos n i ∧
    q.val (.inl (p,true)) = rightPos n i ∧ s p=true then (-1:ℂ) else 1)

theorem canonical_rename {m u n : ℕ} (π : Equiv.Perm (Fin m)) (q : Shape m u n)
    (i : Fin (n-1)) (a : Label m u) :
    canonicalPos (step (renameShape π q).val i) a = canonicalPos (step q.val i) (namePerm π a) := by
  rcases a with ⟨p,b⟩ | r
  · cases b <;> rfl
  · rfl

theorem small_rename {m u n : ℕ} (π : Equiv.Perm (Fin m)) (s : Bits m) (q r : Shape m u n) :
    smallMatrix (s ∘ π) (renameShape π q) (renameShape π r) = smallMatrix s q r := by
  simp only [smallMatrix,Matrix.of_apply,signAt_rename,canonical_rename]
  apply Finset.sum_congr rfl
  intro i _
  change (if ∀ a,canonicalPos (step q.val i) (namePerm π a) = r.val (namePerm π a) then _ else _) = _
  let P (a : Label m u) := canonicalPos (step q.val i) a = r.val a
  change (if ∀ a,P (namePerm π a) then _ else _) = (if ∀ a,P a then _ else _)
  by_cases hp : ∀ a,P a
  · rw [if_pos hp,if_pos (fun a => hp (namePerm π a))]
  · have hn : ¬ ∀ a,P (namePerm π a) := fun h => hp (fun a => by simpa using h ((namePerm π).symm a))
    rw [if_neg hp,if_neg hn]

theorem poly_rename {m u n : ℕ} (π : Equiv.Perm (Fin m)) (s : Bits m) :
    (smallMatrix (u:=u) (n:=n) (s ∘ π)).charpoly = (smallMatrix (u:=u) (n:=n) s).charpoly := by
  have eq : Matrix.reindex (shapePerm π).symm (shapePerm π).symm
      (smallMatrix (u:=u) (n:=n) (s ∘ π)) = smallMatrix s := by
    ext q r
    exact small_rename π s q r
  rw [← eq,Matrix.charpoly_reindex]

end

section


def signEquiv (m : ℕ) : Finset (Fin m) ≃ Bits m where
  toFun := subsetSign
  invFun s := Finset.univ.filter fun p => s p=true
  left_inv t := by ext p; simp [subsetSign]
  right_inv s := by funext p; cases e : s p <;> simp [subsetSign,e]

theorem equivalent_signs {m : ℕ} (a b : Finset (Fin m)) (h : a.card = b.card) :
    ∃ π : Equiv.Perm (Fin m), subsetSign a = subsetSign b ∘ π := by
  have hcard : Fintype.card {p // p ∈ a} = Fintype.card {p // p ∈ b} := by simpa using h
  let inside : {p // p∈a} ≃ {p // p∈b} := Fintype.equivOfCardEq hcard
  let outside : {p // p∉a} ≃ {p // p∉b} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl _ _ hcard)
  let π := ((Equiv.sumCompl (· ∈ a)).symm.trans (inside.sumCongr outside)).trans (Equiv.sumCompl (· ∈ b))
  refine ⟨π,?_⟩
  funext p
  by_cases hp : p∈a
  · have mem : π p ∈ b := by
      simpa only [π,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hp,
        Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl] using (inside ⟨p,hp⟩).property
    simp [subsetSign,hp,mem]
  · have mem : π p ∉ b := by
      simpa only [π,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hp,
        Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr] using (outside ⟨p,hp⟩).property
    simp [subsetSign,hp,mem]

theorem representative_eq {m u n : ℕ} (t : Finset (Fin m)) :
    (smallMatrix (u:=u) (n:=n) (subsetSign t)).charpoly = (representative m u n t.card).charpoly := by
  have ht : t.card ≤ m := by simpa using Finset.card_le_univ t
  have hc : t.card = (firstSet m t.card).card := by simp [firstSet,Nat.min_eq_left ht]
  obtain ⟨π,h⟩ := equivalent_signs t (firstSet m t.card) hc
  rw [h,poly_rename]
  rfl

theorem compressed {m u n : ℕ} (l : Label m u ≃ Fin n) :
    (adjacency n).charpoly = ∏ k ∈ Finset.range (m+1),
      (representative m u n k).charpoly ^ Nat.choose m k := by
  rw [all_blocks l]
  let f (s : Bits m) := (smallMatrix (u:=u) (n:=n) s).charpoly
  calc
    ∏ s, f s = ∏ t : Finset (Fin m), f (subsetSign t) := ((signEquiv m).prod_comp f).symm
    _ = ∏ t ∈ (Finset.univ : Finset (Fin m)).powerset, (representative m u n t.card).charpoly := by
      simp only [Finset.powerset_univ]
      exact Finset.prod_congr rfl fun t _ => representative_eq t
    _ = _ := by
      rw [Finset.prod_powerset]
      simp only [Finset.card_univ,Fintype.card_fin]
      apply Finset.prod_congr rfl
      intro k _
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.prod_powersetCard k (Finset.univ : Finset (Fin m)) (fun j => (representative m u n j).charpoly)

end

section


theorem roots_formula {m u n : ℕ} (l : Label m u ≃ Fin n) :
    (adjacency n).charpoly.roots = calculated m u n := by
  have h := compressed l
  have hn : (∏ k ∈ Finset.range (m+1), (representative m u n k).charpoly ^ m.choose k) ≠ 0 := by
    rw [← h]
    exact (adjacency n).charpoly_monic.ne_zero
  rw [h,Polynomial.roots_prod _ _ hn]
  simp only [Polynomial.roots_pow,calculated]

end

end AdjacentSpectrum

open AdjacentSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_368729.main := by
  intro n
  dsimp only
  let l : Label (n/2) (n%2) ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega)
  have hr := roots_formula l
  refine ⟨block_size l,compressed l,hr,?_⟩
  intro z
  rw [← hr,Polynomial.mem_roots (adjacency n).charpoly_monic.ne_zero,
    Matrix.mem_spectrum_iff_isRoot_charpoly]
