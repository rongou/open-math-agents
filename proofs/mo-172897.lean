import OMAStatements.S_mo_172897
open OMA.S_mo_172897

namespace OrthogonalCounterexample
open Matrix
open LieAlgebra

abbrev Ix := Fin 8
abbrev Mat := Matrix Ix Ix ℂ
abbrev G := ↥(Orthogonal.so Ix ℂ)

def mat (x : G) : Mat := x

lemma skew (x : G) (i j : Ix) : mat x j i = -mat x i j :=
  congrFun (congrFun ((Orthogonal.mem_so Ix ℂ _).mp x.2) i) j

lemma diag_zero (x : G) (i : Ix) : mat x i i = 0 := by
  have h := skew x i i
  linear_combination h / 2

def unit (a b : Ix) : G :=
  ⟨single a b 1 - single b a 1, (Orthogonal.mem_so Ix ℂ _).mpr (by
    ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.neg_apply, single_apply]
    split_ifs <;> grind)⟩

lemma unit_apply (a b i j : Ix) :
    mat (unit a b) i j = (if a = i ∧ b = j then 1 else 0) -
      (if b = i ∧ a = j then 1 else 0) := by
  simp [mat, unit, Matrix.single_apply]

lemma mat_lie (x y : G) : mat ⁅x, y⁆ = mat x * mat y - mat y * mat x := rfl

lemma unit_lie (a b : Ix) (x : G) (i j : Ix) :
    mat ⁅unit a b,x⁆ i j =
      ((if i = a then mat x b j else 0) - (if i = b then mat x a j else 0)) -
      ((if j = b then mat x i a else 0) - (if j = a then mat x i b else 0)) := by
  classical
  rw [mat_lie]
  simp only [Matrix.sub_apply, Matrix.mul_apply, unit_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  congr 1 <;> congr 1 <;>
    first
    | rw [Finset.sum_eq_single b]
      · by_cases h : i = a <;> simp [h, eq_comm]
      · intro k _ hk; simp [show b ≠ k from Ne.symm hk]
      · simp
    | rw [Finset.sum_eq_single a]
      · by_cases h : i = b <;> simp [h, eq_comm]
      · intro k _ hk; simp [show a ≠ k from Ne.symm hk]
      · simp
    | rw [Finset.sum_eq_single a]
      · by_cases h : j = b <;> simp [h, eq_comm]
      · intro k _ hk; simp [show a ≠ k from Ne.symm hk]
      · simp
    | rw [Finset.sum_eq_single b]
      · by_cases h : j = a <;> simp [h, eq_comm]
      · intro k _ hk; simp [show b ≠ k from Ne.symm hk]
      · simp

lemma unit_twice (a b : Ix) (hab : a ≠ b) (x : G) (i j : Ix) :
    mat ⁅unit a b, ⁅unit a b,x⁆⁆ i j =
      if ((i = a ∨ i = b) ↔ (j = a ∨ j = b)) then 0 else -mat x i j := by
  have hba := hab.symm
  simp only [unit_lie]
  by_cases hi : i = a <;> by_cases hi' : i = b <;>
    by_cases hj : j = a <;> by_cases hj' : j = b <;>
    simp [hi, hi', hj, hj', hab, hba, diag_zero] at * <;> try contradiction <;> try ring
  all_goals linear_combination -2 * skew x a b

lemma unit_ne (a b : Ix) (h : a ≠ b) : unit a b ≠ 0 := by
  intro e
  have he := congrArg (fun x : G => mat x a b) e
  change mat (unit a b) a b = 0 at he
  simpa [unit_apply, h, h.symm] using he

lemma unit_flip (a b : Ix) : unit b a = -unit a b := by
  apply Subtype.ext
  change mat (unit b a) = -mat (unit a b)
  ext i j
  simp only [unit_apply, Matrix.neg_apply]
  ring

set_option maxHeartbeats 1500000 in
lemma unit_bridge (a b c : Ix) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ⁅unit c a, unit a b⁆ = unit c b := by
  apply Subtype.ext
  change mat ⁅unit c a,unit a b⁆ = mat (unit c b)
  ext i j
  rw [unit_lie]
  simp only [unit_apply]
  by_cases hi : c = i <;> by_cases hj : b = j <;> by_cases ha : a = i <;> by_cases hb : a = j <;> by_cases hbi : b = i <;> by_cases hcj : c = j <;> simp_all [eq_comm] <;> grind

def cut (a b : Ix) (x : G) : G := -⁅unit a b, ⁅unit a b,x⁆⁆

lemma cut_apply (a b : Ix) (h : a ≠ b) (x : G) (i j : Ix) :
    mat (cut a b x) i j =
      if ((i = a ∨ i = b) ↔ (j = a ∨ j = b)) then 0 else mat x i j := by
  change -mat ⁅unit a b, ⁅unit a b,x⁆⁆ i j = _
  rw [unit_twice a b h]
  split <;> simp

def cuts (a : Ix) (l : List Ix) (x : G) : G :=
  l.foldr (cut a) x

lemma cuts_apply (a : Ix) (l : List Ix) (x : G) (i j : Ix)
    (h : ∀ b ∈ l, a ≠ b) :
    mat (cuts a l x) i j =
      if ∀ b ∈ l, ¬ ((i = a ∨ i = b) ↔ (j = a ∨ j = b)) then mat x i j else 0 := by
  induction l with
  | nil => simp [cuts]
  | cons b l ih =>
    change mat (cut a b (cuts a l x)) i j = _
    rw [cut_apply a b (h b (by simp)), ih (fun c hc => h c (by simp [hc]))]
    simp only [List.mem_cons, forall_eq_or_imp]
    split_ifs <;> tauto

lemma cuts_mem (I : LieIdeal ℂ G) (a : Ix) (l : List Ix) {x : G} (hx : x ∈ I) :
    cuts a l x ∈ I := by
  induction l with
  | nil => exact hx
  | cons b l ih => exact I.neg_mem (I.lie_mem (I.lie_mem ih))

lemma exists_extra (a b i j : Ix) : ∃ k : Ix, k ≠ a ∧ k ≠ b ∧ k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hs : (Finset.univ : Finset Ix) ⊆ {a,b,i,j} := by
    intro k _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hc := Finset.card_le_card hs
  have hd : ({a,b,i,j} : Finset Ix).card ≤ 4 := by
    calc
      _ ≤ ({b,i,j} : Finset Ix).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({i,j} : Finset Ix).card + 2 := by
        have := Finset.card_insert_le b ({i,j} : Finset Ix)
        omega
      _ ≤ ({j} : Finset Ix).card + 3 := by
        have := Finset.card_insert_le i ({j} : Finset Ix)
        omega
      _ = 4 := by simp
  simp at hc
  omega

lemma isolate (a b : Ix) (hab : a ≠ b) (x : G) :
    let l := (List.finRange 8).filter (fun k => decide (k ≠ a ∧ k ≠ b))
    cuts a l (cuts b l x) = mat x a b • unit a b := by
  classical
  dsimp only
  let l := (List.finRange 8).filter (fun k => decide (k ≠ a ∧ k ≠ b))
  have hl (k : Ix) : k ∈ l ↔ k ≠ a ∧ k ≠ b := by simp [l]
  apply Subtype.ext
  change mat (cuts a l (cuts b l x)) = mat x a b • mat (unit a b)
  ext i j
  rw [cuts_apply _ _ _ _ _ (fun k hk => ((hl k).mp hk).1.symm),
      cuts_apply _ _ _ _ _ (fun k hk => ((hl k).mp hk).2.symm)]
  simp only [Matrix.smul_apply, smul_eq_mul, unit_apply]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl,rfl⟩
    simp [hab, hab.symm, hl] <;> grind
  by_cases h' : i = b ∧ j = a
  · rcases h' with ⟨rfl,rfl⟩
    simp [hab, hab.symm, hl, skew x j i] <;> grind
  have hz : ¬ ((∀ k ∈ l, ¬ ((i = a ∨ i = k) ↔ (j = a ∨ j = k))) ∧
      (∀ k ∈ l, ¬ ((i = b ∨ i = k) ↔ (j = b ∨ j = k)))) := by
    rintro ⟨ha,hb⟩
    obtain ⟨k,hka,hkb,hki,hkj⟩ := exists_extra a b i j
    specialize ha k ((hl k).mpr ⟨hka,hkb⟩)
    specialize hb k ((hl k).mpr ⟨hka,hkb⟩)
    simp only [hki.symm, hkj.symm, or_false] at ha hb
    grind
  have h₁ : ¬ (a = i ∧ b = j) := by grind
  have h₂ : ¬ (b = i ∧ a = j) := by grind
  simp only [h₁,h₂, if_false, sub_self, mul_zero]
  split_ifs <;> tauto

lemma unit_of_mem (I : LieIdeal ℂ G) {x : G} (hx : x ∈ I)
    (a b : Ix) (h : mat x a b ≠ 0) : unit a b ∈ I := by
  have hab : a ≠ b := by
    rintro rfl
    exact h (diag_zero x a)
  have he := isolate a b hab x
  dsimp only at he
  let l := (List.finRange 8).filter (fun k => decide (k ≠ a ∧ k ≠ b))
  have hi := cuts_mem I a l (cuts_mem I b l hx)
  change cuts a _ (cuts b _ x) ∈ I at hi
  rw [he] at hi
  simpa [smul_smul, h] using I.smul_mem (mat x a b)⁻¹ hi

lemma units_span_ideal (I : LieIdeal ℂ G) (a b : Ix) (hab : a ≠ b)
    (h : unit a b ∈ I) (x : G) : x ∈ I := by
  have hf (i j : Ix) : unit i j ∈ I := by
    have ha (k : Ix) : unit k b ∈ I := by
      by_cases hka : k = a
      · simpa [hka]
      by_cases hkb : k = b
      · subst k
        have hz : unit b b = 0 := by apply Subtype.ext; simp [unit]
        rw [hz]; exact I.zero_mem
      rw [← unit_bridge a b k hab (Ne.symm hka) (Ne.symm hkb)]
      exact I.lie_mem h
    have hb (k : Ix) : unit b k ∈ I := unit_flip k b ▸ I.neg_mem (ha k)
    by_cases hi : i = b
    · simpa [hi] using hb j
    by_cases hj : j = b
    · simpa [hj] using ha i
    by_cases hij : i = j
    · subst j
      have hz : unit i i = 0 := by apply Subtype.ext; simp [unit]
      rw [hz]; exact I.zero_mem
    rw [← unit_bridge b j i (Ne.symm hj) (Ne.symm hi) (Ne.symm hij)]
    exact I.lie_mem (hb j)
  have hs : x = (1 / 2 : ℂ) • ∑ i : Ix, ∑ j : Ix, mat x i j • unit i j := by
    apply Subtype.ext
    ext i j
    change mat x i j = (1 / 2 : ℂ) * ∑ a : Ix, ∑ b : Ix, mat x a b * mat (unit a b) i j
    simp only [unit_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [ite_and]
    simp [Finset.sum_ite_eq', skew x i j]
    <;> ring
  rw [hs]
  exact I.smul_mem _ (I.toSubmodule.sum_mem fun i _ =>
    I.toSubmodule.sum_mem fun j _ => I.smul_mem _ (hf i j))

set_option maxHeartbeats 1500000 in
instance : IsSimple ℂ G where
  eq_bot_or_eq_top I := by
    by_cases h : I = ⊥
    · exact Or.inl h
    right
    apply top_unique
    intro y _
    have hex : ∃ x ∈ I, x ≠ (0 : G) := by
      by_contra! hn
      apply h
      apply bot_unique
      intro x hx
      simpa using hn x hx
    obtain ⟨x,hx,hx0⟩ := hex
    have hn : ∃ a b, mat x a b ≠ 0 := by
      by_contra! hn
      apply hx0
      apply Subtype.ext
      ext i j
      exact hn i j
    obtain ⟨a,b,hab⟩ := hn
    have hd : a ≠ b := by rintro rfl; exact hab (diag_zero x a)
    exact units_span_ideal I a b hd (unit_of_mem I hx a b hab) y
  non_abelian := by
    intro h
    have hz : ⁅unit 2 0, unit 0 1⁆ = 0 := by
      rcases h with ⟨h⟩
      exact h _ _
    rw [unit_bridge 0 1 2 (by decide) (by decide) (by decide)] at hz
    exact unit_ne 2 1 (by decide) hz

abbrev Q := Fin 4

def ltSlot (i : Q) : Ix := ⟨2 * i.val, by omega⟩
def rtSlot (i : Q) : Ix := ⟨2 * i.val + 1, by omega⟩

noncomputable def weight (s : Equiv.Perm Ix) : ℂ :=
  ((Equiv.Perm.sign s : ℤˣ) : ℤ)

noncomputable def termP (X : Q → Mat) (s : Ix → Ix) : ℂ :=
  ∏ k, X k (s (ltSlot k)) (s (rtSlot k))

noncomputable def pf : MultilinearMap ℂ (fun _ : Q => Mat) ℂ :=
  MultilinearMap.mk' (fun X => ∑ s : Equiv.Perm Ix, weight s * termP X s)
    (by
      intro X i A B
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      fin_cases i <;>
        simp [termP, Fin.prod_univ_four, Function.update, Matrix.add_apply, ltSlot, rtSlot] <;> ring)
    (by
      intro X i c A
      simp only [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      fin_cases i <;>
        simp [termP, Fin.prod_univ_four, Function.update, Matrix.smul_apply, smul_eq_mul, ltSlot, rtSlot] <;> ring)

lemma weight_swap (s : Equiv.Perm Ix) (i j : Ix) (h : i ≠ j) :
    weight (s * Equiv.swap i j) = -weight s := by
  simp [weight, Equiv.Perm.sign_swap h]

lemma update_swap (s : Equiv.Perm Ix) (i j : Ix) (h : i ≠ j) :
    Function.update (⇑(s * Equiv.swap i j)) j ((s * Equiv.swap i j) i) =
      Function.update (⇑s) i (s j) := by
  funext k
  by_cases hk : k = i
  · subst k; simp [h]
  by_cases hk' : k = j
  · subst k; simp [hk]
  simp [Function.update_of_ne, hk, hk', Equiv.swap_apply_of_ne_of_ne]

noncomputable def dP (Z : Mat) (X : Q → Mat) (i j : Ix) (s : Equiv.Perm Ix) : ℂ :=
  weight s * (Z (s i) (s j) * termP X (Function.update (⇑s) i (s j)))

lemma dP_sum (z : G) (X : Q → Mat) :
    (∑ i, ∑ j, ∑ s, dP (mat z) X i j s) = 0 := by
  let S : Ix → Ix → ℂ := fun i j => ∑ s, dP (mat z) X i j s
  change (∑ i, ∑ j, S i j) = 0
  have ha (i j : Ix) : S i j = -S j i := by
    by_cases h : i = j
    · subst j
      simp [S, dP, diag_zero]
    rw [show S j i = ∑ s : Equiv.Perm Ix, dP (mat z) X j i (s * Equiv.swap i j) from
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) _).symm]
    simp only [S, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [dP, dP, weight_swap _ _ _ h, update_swap _ _ _ h]
    simp [neg_mul]
  have he : (∑ i, ∑ j, S i j) = -(∑ i, ∑ j, S i j) := by
    conv_lhs =>
      arg 2
      ext i
      arg 2
      ext j
      rw [ha i j]
    simp only [Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  linear_combination he / 2

lemma comm_apply (z : G) (A : Mat) (i j : Ix) :
    (mat z * A - A * mat z) i j =
      (∑ k, mat z i k * A k j) + ∑ k, mat z j k * A i k := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [skew z j k]
  ring

lemma sum8 (f : Ix → ℂ) : (∑ i, f i) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

set_option maxHeartbeats 1500000 in
lemma summand_deriv (z : G) (X : Q → Mat) (s : Equiv.Perm Ix) :
    (∑ k, weight s * termP
      (Function.update X k (mat z * X k - X k * mat z)) s) =
      ∑ i : Ix, ∑ j : Ix, dP (mat z) X i j s := by
  simp only [dP]
  have hsum (i : Ix) : (∑ j : Ix, mat z (s i) (s j) *
      termP X (Function.update (⇑s) i (s j))) =
      ∑ j : Ix, mat z (s i) j * termP X (Function.update (⇑s) i j) :=
    Equiv.sum_comp s (fun j => mat z (s i) j * termP X (Function.update (⇑s) i j))
  simp only [← Finset.mul_sum, hsum]
  simp only [sum8, Fin.sum_univ_four, termP, Fin.prod_univ_four,
    show ltSlot 0 = (0 : Ix) from rfl,
    show rtSlot 0 = (1 : Ix) from rfl,
    show ltSlot 1 = (2 : Ix) from rfl,
    show rtSlot 1 = (3 : Ix) from rfl,
    show ltSlot 2 = (4 : Ix) from rfl,
    show rtSlot 2 = (5 : Ix) from rfl,
    show ltSlot 3 = (6 : Ix) from rfl,
    show rtSlot 3 = (7 : Ix) from rfl]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, comm_apply, sum8]
  ring

set_option maxHeartbeats 1500000 in
lemma pf_inv (z : G) (X : Q → Mat) :
    (∑ k, pf (Function.update X k (mat z * X k - X k * mat z))) = 0 := by
  change (∑ k : Q, ∑ s : Equiv.Perm Ix, weight s * termP
    (Function.update X k (mat z * X k - X k * mat z)) s) = 0
  rw [Finset.sum_comm]
  simp_rw [summand_deriv]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  exact dP_sum z X

lemma mat_update (x : Fin 6 → G) (i : Fin 6) (y : G) :
    (fun j => mat (Function.update x i y j)) =
      Function.update (fun j => mat (x j)) i (mat y) := by
  funext j
  by_cases h : j = i <;> simp [h, Function.update_of_ne]

def inputs (x : Fin 6 → G) : Q → Mat :=
  ![mat (x 0) * mat (x 2) * mat (x 4), mat (x 1), mat (x 3), mat (x 5)]

lemma pf_add (X : Q → Mat) (k : Q) (A B : Mat) :
    pf (Function.update X k (A + B)) =
      pf (Function.update X k A) + pf (Function.update X k B) :=
  pf.map_update_add _ _ _ _

lemma pf_smul (X : Q → Mat) (k : Q) (c : ℂ) (A : Mat) :
    pf (Function.update X k (c • A)) = c • pf (Function.update X k A) :=
  pf.map_update_smul _ _ _ _

lemma pf_at (A B C D : Mat) (i : Q) (X : Mat) :
    Function.update (![A,B,C,D] : Q → Mat) i X =
      ![if i = 0 then X else A, if i = 1 then X else B,
        if i = 2 then X else C, if i = 3 then X else D] := by
  funext j
  fin_cases j
  · change Function.update (![A,B,C,D] : Q → Mat) i X 0 = (if i = 0 then X else A)
    by_cases h : i = 0
    · subst i
      simp
    · rw [if_neg h, Function.update_of_ne (Ne.symm h)] <;> rfl
  · change Function.update (![A,B,C,D] : Q → Mat) i X 1 = (if i = 1 then X else B)
    by_cases h : i = 1
    · subst i
      simp
    · rw [if_neg h, Function.update_of_ne (Ne.symm h)] <;> rfl
  · change Function.update (![A,B,C,D] : Q → Mat) i X 2 = (if i = 2 then X else C)
    by_cases h : i = 2
    · subst i
      simp
    · rw [if_neg h, Function.update_of_ne (Ne.symm h)] <;> rfl
  · change Function.update (![A,B,C,D] : Q → Mat) i X 3 = (if i = 3 then X else D)
    by_cases h : i = 3
    · subst i
      simp
    · rw [if_neg h, Function.update_of_ne (Ne.symm h)] <;> rfl

lemma in_update (x : Fin 6 → G) (i : Fin 6) (y : G) :
    inputs (Function.update x i y) =
      Function.update (inputs x) (![0,1,0,2,0,3] i)
        (![mat y * mat (x 2) * mat (x 4), mat y,
           mat (x 0) * mat y * mat (x 4), mat y, mat (x 0) * mat (x 2) * mat y, mat y] i) := by
  fin_cases i <;> simp [inputs, pf_at, mat_update, Function.update_of_ne]

set_option maxHeartbeats 1000000 in
noncomputable def form : MultilinearMap ℂ (fun _ : Fin 6 => G) ℂ :=
  MultilinearMap.mk' (fun x => pf (inputs x))
    (by
      intro x i A B
      fin_cases i
      all_goals simp only [in_update]
      all_goals
        first
        | simpa [add_mul, mul_add, show mat (A + B) = mat A + mat B from rfl] using
            pf_add (inputs x) 0 (mat A * mat (x 2) * mat (x 4)) (mat B * mat (x 2) * mat (x 4))
        | simpa [add_mul, mul_add, show mat (A + B) = mat A + mat B from rfl] using
            pf_add (inputs x) 1 (mat A) (mat B)
        | simpa [add_mul, mul_add, show mat (A + B) = mat A + mat B from rfl] using
            pf_add (inputs x) 0 (mat (x 0) * mat A * mat (x 4)) (mat (x 0) * mat B * mat (x 4))
        | simpa [add_mul, mul_add, show mat (A + B) = mat A + mat B from rfl] using
            pf_add (inputs x) 2 (mat A) (mat B)
        | simpa [add_mul, mul_add, show mat (A + B) = mat A + mat B from rfl] using
            pf_add (inputs x) 0 (mat (x 0) * mat (x 2) * mat A) (mat (x 0) * mat (x 2) * mat B)
        | simpa [add_mul, mul_add, show mat (A + B) = mat A + mat B from rfl] using
            pf_add (inputs x) 3 (mat A) (mat B))
    (by
      intro x i c A
      fin_cases i
      all_goals simp only [in_update]
      all_goals
        first
        | simpa [smul_mul_assoc, mul_smul_comm, show mat (c • A) = c • mat A from rfl] using
            pf_smul (inputs x) 0 c (mat A * mat (x 2) * mat (x 4))
        | simpa [smul_mul_assoc, mul_smul_comm, show mat (c • A) = c • mat A from rfl] using
            pf_smul (inputs x) 1 c (mat A)
        | simpa [smul_mul_assoc, mul_smul_comm, show mat (c • A) = c • mat A from rfl] using
            pf_smul (inputs x) 0 c (mat (x 0) * mat A * mat (x 4))
        | simpa [smul_mul_assoc, mul_smul_comm, show mat (c • A) = c • mat A from rfl] using
            pf_smul (inputs x) 2 c (mat A)
        | simpa [smul_mul_assoc, mul_smul_comm, show mat (c • A) = c • mat A from rfl] using
            pf_smul (inputs x) 0 c (mat (x 0) * mat (x 2) * mat A)
        | simpa [smul_mul_assoc, mul_smul_comm, show mat (c • A) = c • mat A from rfl] using
            pf_smul (inputs x) 3 c (mat A))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma form_inv_aux (P : MultilinearMap ℂ (fun _ : Q => Mat) ℂ)
    (hP : ∀ (z : G) (X : Q → Mat),
      (∑ k, P (Function.update X k (mat z * X k - X k * mat z))) = 0)
    (z : G) (x : Fin 6 → G) :
    (∑ i, P (inputs (Function.update x i ⁅z,x i⁆))) = 0 := by
  have hh := hP z (inputs x)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one] at hh
  have he : mat z * inputs x 0 - inputs x 0 * mat z =
      ((mat z * mat (x 0) - mat (x 0) * mat z) * mat (x 2) * mat (x 4) +
      mat (x 0) * (mat z * mat (x 2) - mat (x 2) * mat z) * mat (x 4)) +
      mat (x 0) * mat (x 2) * (mat z * mat (x 4) - mat (x 4) * mat z) := by
    change mat z * (mat (x 0) * mat (x 2) * mat (x 4)) - _ = _
    change _ - (mat (x 0) * mat (x 2) * mat (x 4)) * mat z = _
    noncomm_ring
  rw [he, P.map_update_add, P.map_update_add] at hh
  simp only [in_update, mat_lie, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [inputs] at hh ⊢
  linear_combination hh

lemma form_inv : AdjointInvariant form := by
  intro z x
  exact form_inv_aux pf pf_inv z x

def H (k : Q) : G := unit (ltSlot k) (rtSlot k)

lemma H_entry (a : Q) (i j : Ix) :
    mat (H a) i j =
      if i = ltSlot a ∧ j = rtSlot a then 1
      else if i = rtSlot a ∧ j = ltSlot a then -1 else 0 := by
  have hh : ltSlot a ≠ rtSlot a := by
    simp [ltSlot, rtSlot, Fin.ext_iff]
  rw [H, unit_apply]
  by_cases h : i = ltSlot a ∧ j = rtSlot a <;>
    by_cases h' : i = rtSlot a ∧ j = ltSlot a <;>
    simp_all [eq_comm] <;> grind

lemma slot_ne (a b : Q) (h : a ≠ b) :
    ltSlot a ≠ ltSlot b ∧ ltSlot a ≠ rtSlot b ∧ rtSlot a ≠ ltSlot b ∧ rtSlot a ≠ rtSlot b := by
  simp only [ltSlot, rtSlot, ne_eq, Fin.ext_iff] at *
  omega

lemma H_mul (a b : Q) (h : a ≠ b) : mat (H a) * mat (H b) = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := slot_ne a b h
  simp only [H_entry]
  split_ifs <;> (try ring) <;> grind

lemma H_cube : mat (H 0) * mat (H 0) * mat (H 0) = -mat (H 0) := by
  ext i j
  change _ = -(mat (H 0) i j)
  simp only [Matrix.mul_apply, H_entry, show ltSlot 0 = 0 from rfl, show rtSlot 0 = 1 from rfl]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] <;> norm_num

def pos (k : Fin 3) (b : Bool) : Fin 6 := ⟨2*k.val + b.toNat, by cases b <;> simp <;> omega⟩

def label (k : Fin 3) : Q := k.succ

def enc (i : Fin 6) : Fin 3 × Bool := (⟨i.val / 2, by omega⟩, i.val % 2 == 1)

lemma enc_pos (k : Fin 3) (b : Bool) : enc (pos k b) = (k,b) := by
  fin_cases k <;> cases b <;> rfl

lemma pos_enc (i : Fin 6) : pos (enc i).1 (enc i).2 = i := by
  fin_cases i <;> rfl

lemma label_ne (k : Fin 3) : label k ≠ 0 := by
  fin_cases k <;> decide

lemma label_inj : Function.Injective label := by
  intro a b h
  exact Fin.succ_injective _ h

def typ (s : Fin 3 → Bool) (i : Fin 6) : Q :=
  if (enc i).2 = s (enc i).1 then 0 else label (enc i).1

def tuple (s : Fin 3 → Bool) (i : Fin 6) : G := H (typ s i)

lemma typ_pos (s : Fin 3 → Bool) (k : Fin 3) (b : Bool) :
    typ s (pos k b) = if b = s k then 0 else label k := by
  simp [typ, enc_pos]

noncomputable def score (s : Fin 3 → Bool) : ℂ :=
  ∏ k, if s k then (-1 : ℂ) else 1

noncomputable def test (f : (Fin 6 → G) → ℂ) : ℂ :=
  ∑ s : Fin 3 → Bool, score s * f (tuple s)

lemma H_comm (a b : Q) : ⁅H a,H b⁆ = 0 := by
  by_cases h : a = b
  · subst b; exact lie_self _
  apply Subtype.ext
  change mat ⁅H a,H b⁆ = 0
  rw [mat_lie, H_mul a b h, H_mul b a (Ne.symm h), sub_self]

lemma join_twice (q : Q) (hq : q ≠ 1) :
    ⁅unit (rtSlot 1) (rtSlot q), ⁅unit (rtSlot 1) (rtSlot q), H 1⁆⁆ = -H 1 := by
  have ⟨h₁,h₂,h₃,h₄⟩ := slot_ne 1 q hq.symm
  have hh : ltSlot 1 ≠ rtSlot 1 := by decide
  apply Subtype.ext
  ext i j
  change mat ⁅unit (rtSlot 1) (rtSlot q), ⁅unit (rtSlot 1) (rtSlot q), H 1⁆⁆ i j =
    -mat (H 1) i j
  rw [unit_twice _ _ h₄]
  simp only [H_entry]
  split_ifs <;> (try ring) <;> grind

lemma join_zero (q a : Q) (ha : a ≠ 1) (hq : a ≠ q) :
    ⁅unit (rtSlot 1) (rtSlot q), H a⁆ = 0 := by
  have ⟨_,_,h₁,h₂⟩ := slot_ne 1 a ha.symm
  have ⟨_,_,h₃,h₄⟩ := slot_ne q a hq.symm
  apply Subtype.ext
  ext i j
  change mat ⁅unit (rtSlot 1) (rtSlot q), H a⁆ i j = 0
  simp only [unit_lie, H_entry]
  simp [h₁,h₂,h₃,h₄]
  
lemma trace_single (R : Representation G) (X W : G) (l : List G)
    (hX : ⁅W, ⁅W,X⁆⁆ = -X) (hl : ∀ Y ∈ l, ⁅W,Y⁆ = 0) :
    Matrix.trace ((R.act X) * (l.map R.act).prod) = 0 := by
  let A := R.act W
  let B := R.act X
  let P := (l.map R.act).prod
  have hc : Commute A P := by
    dsimp [P]
    induction l with
    | nil => simp
    | cons x l ih =>
      change Commute A (R.act x * (l.map R.act).prod)
      have hx : Commute A (R.act x) := by
        apply sub_eq_zero.mp
        change R.act W * R.act x - R.act x * R.act W = 0
        rw [← R.map_bracket, hl x (by simp), map_zero]
      exact hx.mul_right (ih (fun y hy => hl y (by simp [hy])))
  have hh : A * (A * B - B * A) - (A * B - B * A) * A = -B := by
    dsimp [A, B]
    rw [← R.map_bracket, ← R.map_bracket, hX, map_neg]
  let C := A * B - B * A
  have hz : (A * (C * P) - (C * P) * A).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A, sub_self]
  have he : A * (C * P) - (C * P) * A = (A * C - C * A) * P := by
    calc
      _ = (A * C) * P - C * (P * A) := by simp only [mul_assoc]
      _ = _ := by
        rw [← hc.eq]
        noncomm_ring
  change A * C - C * A = -B at hh
  rw [he, hh, neg_mul, Matrix.trace_neg, neg_eq_zero] at hz
  exact hz

lemma pairwise_act (R : Representation G) (s : Fin 3 → Bool) (l : List (Fin 6)) :
    (l.map (fun i => R.act (tuple s i))).Pairwise Commute := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.pairwise_cons, ih, and_true]
    intro m hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    apply sub_eq_zero.mp
    rw [← R.map_bracket]
    rw [show ⁅tuple s a, tuple s b⁆ = 0 from H_comm _ _, map_zero]

lemma typ_unique (s : Fin 3 → Bool) (k : Fin 3) (i : Fin 6)
    (h : typ s i = label k) : i = pos k (!(s k)) := by
  by_cases h' : (enc i).2 = s (enc i).1
  · simp [typ, h', (label_ne k).symm] at h
  have he : (enc i).1 = k := label_inj (by simpa [typ,h'] using h)
  have hb : (enc i).2 = !(s k) := by
    rw [he] at h'
    cases h₁ : (enc i).2 <;> cases h₂ : s k <;> simp_all
  rw [← pos_enc i, he, hb]

lemma swap_pos_pos (k j : Fin 3) (b : Bool) :
    Equiv.swap (pos k false) (pos k true) (pos j b) =
      pos j (if j = k then !b else b) := by
  by_cases h : j = k
  · subst j
    have hh : pos k false ≠ pos k true := by
      intro e
      have := congrArg enc e
      simp [enc_pos] at this
    cases b <;> simp [hh]
  simp only [h, if_false]
  apply Equiv.swap_apply_of_ne_of_ne <;>
    intro he <;> exact h (by simpa [enc_pos] using congrArg (fun i => (enc i).1) he)

lemma swap_tuple (s : Fin 3 → Bool) (k : Fin 3) (i : Fin 6) :
    tuple (Function.update s k (!(s k))) i =
      tuple s (Equiv.swap (pos k false) (pos k true) i) := by
  obtain ⟨j,b,h⟩ : ∃ j b, i = pos j b := ⟨_,_,(pos_enc i).symm⟩
  subst i
  simp only [tuple, swap_pos_pos, typ_pos]
  by_cases hj : j = k
  · subst j
    cases b <;> cases hs : s k <;> simp [hs]
  simp [hj, Function.update_of_ne]

def flip (k : Fin 3) : (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
  toFun s := Function.update s k (!(s k))
  invFun s := Function.update s k (!(s k))
  left_inv s := by
    funext j
    by_cases h : j = k <;> simp [h, Function.update_of_ne]
  right_inv s := by
    funext j
    by_cases h : j = k <;> simp [h, Function.update_of_ne]

lemma score_flip (k : Fin 3) (s : Fin 3 → Bool) :
    score (flip k s) = -score s := by
  fin_cases k <;> simp [score, flip, Fin.prod_univ_three, Function.update_of_ne] <;>
    cases s 0 <;> cases s 1 <;> cases s 2 <;> simp

lemma perm_of_nodup {a b : List (Fin 6)} (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ i, i ∈ a ↔ i ∈ b) : a.Perm b := by
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i ∈ a
  · rw [List.count_eq_one_of_mem ha hi, List.count_eq_one_of_mem hb ((h i).mp hi)]
  · have hj : i ∉ b := fun hj => hi ((h i).mpr hj)
    rw [List.count_eq_zero.mpr hi, List.count_eq_zero.mpr hj]

lemma block_swap (s : Fin 3 → Bool) (k : Fin 3) (l : List (Fin 6))
    (hl : l.Nodup) (h : pos k false ∈ l ↔ pos k true ∈ l) (R : Representation G) :
    ((l.map fun i => R.act (tuple (flip k s) i)).prod).trace =
      ((l.map fun i => R.act (tuple s i)).prod).trace := by
  let p := Equiv.swap (pos k false) (pos k true)
  have hp : (l.map p).Perm l := by
    apply perm_of_nodup (hl.map p.injective) hl
    intro i
    have hmem : i ∈ l.map p ↔ p i ∈ l := by
      constructor
      · intro hi
        obtain ⟨j,hj,e⟩ := List.mem_map.mp hi
        have he : p (p j) = j := by simp [p]
        rwa [← e, he] 
      · intro hi
        exact List.mem_map.mpr ⟨p i,hi,by simp [p]⟩
    rw [hmem]
    by_cases ha : i = pos k false
    · simp [ha, p, h]
    by_cases hb : i = pos k true
    · simp [hb, p, h]
    simp [p, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hm := (hp.symm.map (fun i => R.act (tuple s i))).prod_eq' (pairwise_act R s l)
  simp only [List.map_map] at hm
  rw [hm]
  congr 2
  apply List.map_congr_left
  intro i _
  rw [show tuple (flip k s) i = tuple s (p i) from swap_tuple s k i]
  rfl

lemma block_zero (s : Fin 3 → Bool) (l : List (Fin 6)) (hl : l.Nodup)
    (h₁ : pos 0 (!(s 0)) ∈ l)
    (h : ∀ k, ¬ (pos k false ∈ l ∧ pos k true ∈ l)) (R : Representation G) :
    ((l.map fun i => R.act (tuple s i)).prod).trace = 0 := by
  let i := pos 0 (!(s 0))
  have hi : typ s i = 1 := by
    rw [typ_pos]
    cases s 0 <;> rfl
  have hmiss : ∃ q : Q, q ≠ 1 ∧ ∀ j ∈ l, typ s j ≠ q := by
    by_contra! hh
    obtain ⟨j,hj,hj0⟩ := hh 0 (by decide)
    obtain ⟨k,b,rfl⟩ : ∃ k b, j = pos k b := ⟨_,_,(pos_enc j).symm⟩
    have hb : b = s k := by
      by_contra hn
      simp [typ_pos, hn, label_ne] at hj0
    have ht : pos k (!(s k)) ∈ l := by
      by_cases hk : k = 0
      · simpa [hk] using h₁
      have hkl : label k ≠ 1 := fun e => hk (label_inj e)
      obtain ⟨t,ht,hte⟩ := hh (label k) hkl
      rwa [typ_unique s k t hte] at ht
    apply h k
    subst b
    cases hs : s k <;> simp [hs] at ht hj ⊢ <;> tauto
  obtain ⟨q,hq,hmiss⟩ := hmiss
  have hp := ((List.perm_cons_erase h₁).map (fun i => R.act (tuple s i))).prod_eq'
    (pairwise_act R s l)
  rw [hp]
  simp only [List.map_cons, List.prod_cons]
  change ((R.act (tuple s i)) * ((l.erase i).map (fun j => R.act (tuple s j))).prod).trace = 0
  change (R.act (H (typ s i)) * ((l.erase i).map (fun j => R.act (tuple s j))).prod).trace = 0
  rw [hi]
  change (R.act (H 1) * ((l.erase i).map (R.act ∘ tuple s)).prod).trace = 0
  rw [← List.map_map]
  apply trace_single R (H 1) (unit (rtSlot 1) (rtSlot q)) _ (join_twice q hq)
  intro Y hY
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hY
  apply join_zero
  · intro he
    have hj' : j = i := typ_unique s 0 j he
    subst j
    have hn := (List.nodup_cons.mp (hl.perm (List.perm_cons_erase h₁))).1
    exact hn hj
  · exact hmiss j (List.mem_of_mem_erase hj)

lemma test_trace (blocks : List (Block G 6))
    (hn : (blocks.map Prod.fst).flatten.Nodup)
    (hc : ∀ i : Fin 6, i ∈ (blocks.map Prod.fst).flatten) :
    test (traceProduct blocks) = 0 := by
  classical
  by_cases h : ∃ k : Fin 3, ∃ B ∈ blocks, pos k false ∈ B.1 ∧ pos k true ∈ B.1
  · obtain ⟨k,B,hB,hf,ht⟩ := h
    let l := blocks.erase B
    have hp : blocks.Perm (B :: l) := List.perm_cons_erase hB
    have hnd : ((B :: l).map Prod.fst).flatten.Nodup :=
      hn.perm ((hp.map Prod.fst).flatten)
    have hBnd : B.1.Nodup := (List.nodup_flatten.mp hnd).1 _ (by simp)
    have hd : ∀ C ∈ l, List.Disjoint B.1 C.1 := by
      intro C hC
      exact (List.pairwise_cons.mp (List.nodup_flatten.mp hnd).2).1 _ (List.mem_map_of_mem hC)
    have he (s : Fin 3 → Bool) : traceProduct blocks (tuple (flip k s)) =
        traceProduct blocks (tuple s) := by
      have hh (t : Fin 3 → Bool) : traceProduct blocks (tuple t) =
          traceProduct (B :: l) (tuple t) :=
        (hp.map _).prod_eq
      rw [hh, hh]
      simp only [traceProduct, List.map_cons, List.prod_cons]
      rw [block_swap s k _ hBnd (iff_of_true hf ht)]
      congr 1
      congr 1
      apply List.map_congr_left
      intro C hC
      congr 2
      apply List.map_congr_left
      intro i hi
      have hf' : i ≠ pos k false := by
        intro e
        subst i
        exact hd C hC hf hi
      have ht' : i ≠ pos k true := by
        intro e
        subst i
        exact hd C hC ht hi
      rw [show tuple (flip k s) i = tuple s (Equiv.swap (pos k false) (pos k true) i) from swap_tuple s k i,
        Equiv.swap_apply_of_ne_of_ne hf' ht']
    unfold test
    have hsum := Equiv.sum_comp (flip k) (fun s => score s * traceProduct blocks (tuple s))
    simp only [score_flip, he, neg_mul, Finset.sum_neg_distrib] at hsum
    linear_combination -hsum / 2
  · unfold test
    apply Finset.sum_eq_zero
    intro s _
    have hi := hc (pos 0 (!(s 0)))
    obtain ⟨l,hl,hi⟩ := List.mem_flatten.mp hi
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hl
    have hnd : B.1.Nodup := (List.nodup_flatten.mp hn).1 _ (List.mem_map_of_mem hB)
    have hb : ∀ k, ¬ (pos k false ∈ B.1 ∧ pos k true ∈ B.1) :=
      fun k hk => h ⟨k,B,hB,hk⟩
    unfold traceProduct
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨B,hB,block_zero s B.1 hnd hi hb B.2⟩), mul_zero]

lemma test_span (f : (Fin 6 → G) → ℂ)
    (hf : f ∈ Submodule.span ℂ (TraceMonomials G 6)) : test f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨blocks,_,hn,hc,rfl⟩ := hf
    exact test_trace blocks hn hc
  | zero => simp [test]
  | add f g hf hg ihf ihg =>
    have he : test (f + g) = test f + test g := by
      simp [test, mul_add, Finset.sum_add_distrib]
    rw [he, ihf, ihg, add_zero]
  | smul c f hf ih =>
    have he : test (c • f) = c * test f := by
      simp only [test, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, ih, mul_zero]

noncomputable def pairFlip (k : Q) (b : Bool) : Equiv.Perm Ix :=
  if b then Equiv.swap (ltSlot k) (rtSlot k) else 1

lemma pairFlip_weight (k : Q) (b : Bool) :
    weight (pairFlip k b) = if b then -1 else 1 := by
  have hn : ltSlot k ≠ rtSlot k := by simp [ltSlot, rtSlot, Fin.ext_iff]
  cases b <;> simp [pairFlip, weight, Equiv.Perm.sign_swap hn]

lemma pairFlip_other (k j : Q) (b : Bool) (h : j ≠ k) :
    pairFlip k b (ltSlot j) = ltSlot j ∧ pairFlip k b (rtSlot j) = rtSlot j := by
  obtain ⟨ha,hb,hc,hd⟩ := slot_ne j k h
  cases b <;> simp [pairFlip, Equiv.swap_apply_of_ne_of_ne, ha,hb,hc,hd]

lemma pairFlip_here (k : Q) (b : Bool) :
    pairFlip k b (ltSlot k) = (if b then rtSlot k else ltSlot k) ∧
    pairFlip k b (rtSlot k) = (if b then ltSlot k else rtSlot k) := by
  cases b <;> simp [pairFlip]

lemma weight_mul (s t : Equiv.Perm Ix) : weight (s * t) = weight s * weight t := by
  simp [weight]

set_option maxHeartbeats 1000000 in
lemma positive_terms (s : Equiv.Perm Ix) :
    weight s * termP (fun k => mat (H k)) s = 0 ∨
    weight s * termP (fun k => mat (H k)) s = 1 := by
  by_cases h : ∀ k : Q, (s (ltSlot k) = ltSlot k ∧ s (rtSlot k) = rtSlot k) ∨
      (s (ltSlot k) = rtSlot k ∧ s (rtSlot k) = ltSlot k)
  · right
    let b (k : Q) : Bool := decide (s (ltSlot k) = rtSlot k)
    have hb (k : Q) :
        s (ltSlot k) = (if b k then rtSlot k else ltSlot k) ∧
        s (rtSlot k) = (if b k then ltSlot k else rtSlot k) := by
      have hh : ltSlot k ≠ rtSlot k := by simp [ltSlot, rtSlot, Fin.ext_iff]
      rcases h k with hh' | hh' <;> simp [b,hh'.1,hh'.2,hh]
    have hs : s = pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3) := by
      apply Equiv.ext
      intro i
      have hi : ∃ k : Q, i = ltSlot k ∨ i = rtSlot k := by
        fin_cases i
        · exact ⟨0,Or.inl rfl⟩
        · exact ⟨0,Or.inr rfl⟩
        · exact ⟨1,Or.inl rfl⟩
        · exact ⟨1,Or.inr rfl⟩
        · exact ⟨2,Or.inl rfl⟩
        · exact ⟨2,Or.inr rfl⟩
        · exact ⟨3,Or.inl rfl⟩
        · exact ⟨3,Or.inr rfl⟩
      obtain ⟨k,hk | hk⟩ := hi <;> subst i <;> fin_cases k
      · change s (ltSlot 0) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (ltSlot 0)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 0).1, (pairFlip_other 3 0 (b 3) (by decide)).1, (pairFlip_other 2 0 (b 2) (by decide)).1, (pairFlip_other 1 0 (b 1) (by decide)).1, (pairFlip_here 0 (b 0)).1]
      · change s (ltSlot 1) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (ltSlot 1)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 1).1, (pairFlip_other 3 1 (b 3) (by decide)).1, (pairFlip_other 2 1 (b 2) (by decide)).1, (pairFlip_here 1 (b 1)).1]
        split_ifs
        · rw [(pairFlip_other 0 1 (b 0) (by decide)).2]
        · rw [(pairFlip_other 0 1 (b 0) (by decide)).1]
      · change s (ltSlot 2) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (ltSlot 2)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 2).1, (pairFlip_other 3 2 (b 3) (by decide)).1, (pairFlip_here 2 (b 2)).1]
        split_ifs
        · rw [(pairFlip_other 1 2 (b 1) (by decide)).2, (pairFlip_other 0 2 (b 0) (by decide)).2]
        · rw [(pairFlip_other 1 2 (b 1) (by decide)).1, (pairFlip_other 0 2 (b 0) (by decide)).1]
      · change s (ltSlot 3) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (ltSlot 3)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 3).1, (pairFlip_here 3 (b 3)).1]
        split_ifs
        · rw [(pairFlip_other 2 3 (b 2) (by decide)).2, (pairFlip_other 1 3 (b 1) (by decide)).2, (pairFlip_other 0 3 (b 0) (by decide)).2]
        · rw [(pairFlip_other 2 3 (b 2) (by decide)).1, (pairFlip_other 1 3 (b 1) (by decide)).1, (pairFlip_other 0 3 (b 0) (by decide)).1]
      · change s (rtSlot 0) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (rtSlot 0)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 0).2, (pairFlip_other 3 0 (b 3) (by decide)).2, (pairFlip_other 2 0 (b 2) (by decide)).2, (pairFlip_other 1 0 (b 1) (by decide)).2, (pairFlip_here 0 (b 0)).2]
      · change s (rtSlot 1) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (rtSlot 1)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 1).2, (pairFlip_other 3 1 (b 3) (by decide)).2, (pairFlip_other 2 1 (b 2) (by decide)).2, (pairFlip_here 1 (b 1)).2]
        split_ifs
        · rw [(pairFlip_other 0 1 (b 0) (by decide)).1]
        · rw [(pairFlip_other 0 1 (b 0) (by decide)).2]
      · change s (rtSlot 2) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (rtSlot 2)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 2).2, (pairFlip_other 3 2 (b 3) (by decide)).2, (pairFlip_here 2 (b 2)).2]
        split_ifs
        · rw [(pairFlip_other 1 2 (b 1) (by decide)).1, (pairFlip_other 0 2 (b 0) (by decide)).1]
        · rw [(pairFlip_other 1 2 (b 1) (by decide)).2, (pairFlip_other 0 2 (b 0) (by decide)).2]
      · change s (rtSlot 3) =
          (pairFlip 0 (b 0) * pairFlip 1 (b 1) * pairFlip 2 (b 2) * pairFlip 3 (b 3)) (rtSlot 3)
        simp only [Equiv.Perm.mul_apply]
        rw [(hb 3).2, (pairFlip_here 3 (b 3)).2]
        split_ifs
        · rw [(pairFlip_other 2 3 (b 2) (by decide)).1, (pairFlip_other 1 3 (b 1) (by decide)).1, (pairFlip_other 0 3 (b 0) (by decide)).1]
        · rw [(pairFlip_other 2 3 (b 2) (by decide)).2, (pairFlip_other 1 3 (b 1) (by decide)).2, (pairFlip_other 0 3 (b 0) (by decide)).2]
    have hterm (k : Q) : mat (H k) (s (ltSlot k)) (s (rtSlot k)) =
        if b k then -1 else 1 := by
      have hh : ltSlot k ≠ rtSlot k := by simp [ltSlot, rtSlot, Fin.ext_iff]
      rw [(hb k).1, (hb k).2]
      cases b k <;> simp [H_entry,hh,hh.symm]
    simp only [termP,hterm,Fin.prod_univ_four]
    conv_lhs =>
      arg 1
      rw [hs]
    simp only [weight_mul,pairFlip_weight]
    by_cases h0 : b 0 = true <;> by_cases h1 : b 1 = true <;>
      by_cases h2 : b 2 = true <;> by_cases h3 : b 3 = true <;> simp [h0,h1,h2,h3]
  · left
    push_neg at h
    obtain ⟨k,hk,hk'⟩ := h
    have hz : mat (H k) (s (ltSlot k)) (s (rtSlot k)) = 0 := by
      simp only [H_entry]
      split_ifs <;> tauto
    rw [termP, Finset.prod_eq_zero (Finset.mem_univ k) hz, mul_zero]

lemma pf_H_ne : pf (fun k => mat (H k)) ≠ 0 := by
  intro h
  have hr : 0 < ∑ s : Equiv.Perm Ix, (weight s * termP (fun k => mat (H k)) s).re := by
    apply Finset.sum_pos'
    · intro s _
      rcases positive_terms s with hh | hh <;> simp [hh]
    · refine ⟨1,Finset.mem_univ _,?_⟩
      have he (k : Q) : mat (H k) (ltSlot k) (rtSlot k) = 1 := by simp [H_entry]
      simp [weight,termP,he]
  change (∑ s : Equiv.Perm Ix, weight s * termP (fun k => mat (H k)) s) = 0 at h
  have hh := congrArg Complex.reCLM h
  rw [map_sum, map_zero] at hh
  exact (ne_of_gt hr) hh

lemma tuple_false (s : Fin 3 → Bool) (k : Fin 3) :
    tuple s (pos k false) = if s k then H (label k) else H 0 := by
  cases h : s k <;> simp [tuple,typ_pos,h]

lemma tuple_true (s : Fin 3 → Bool) (k : Fin 3) :
    tuple s (pos k true) = if s k then H 0 else H (label k) := by
  cases h : s k <;> simp [tuple,typ_pos,h]

lemma form_at (s : Fin 3 → Bool) (h : s ≠ fun _ => false) :
    form (tuple s) = 0 := by
  change pf (inputs (tuple s)) = _
  have hh : inputs (tuple s) 0 = 0 := by
    change mat (tuple s (pos 0 false)) * mat (tuple s (pos 1 false)) *
      mat (tuple s (pos 2 false)) = 0
    rw [tuple_false,tuple_false,tuple_false]
    cases h₀ : s 0 <;> cases h₁ : s 1 <;> cases h₂ : s 2 <;>
      simp only [h₀,h₁,h₂,Bool.false_eq_true,if_false,if_true] <;> try
        (first
         | rw [H_mul _ _ (by decide), zero_mul]
         | rw [mul_assoc, H_mul _ _ (by decide), mul_zero])
    exfalso
    apply h
    funext k
    fin_cases k <;> assumption
  exact pf.map_coord_zero 0 hh

lemma form_at_zero : form (tuple (fun _ => false)) = -pf (fun k => mat (H k)) := by
  change pf (inputs (tuple (fun _ => false))) = _
  have he : inputs (tuple (fun _ => false)) =
      Function.update (fun k => mat (H k)) 0 ((-1 : ℂ) • mat (H 0)) := by
    funext k
    fin_cases k
    · change mat (tuple (fun _ => false) (pos 0 false)) *
        mat (tuple (fun _ => false) (pos 1 false)) *
        mat (tuple (fun _ => false) (pos 2 false)) = _
      simp [tuple_false,H_cube]
    · change mat (tuple (fun _ => false) (pos 0 true)) = _
      simp [tuple_true, label, Function.update_of_ne]
    · change mat (tuple (fun _ => false) (pos 1 true)) = _
      simp [tuple_true, label, Function.update_of_ne]
    · change mat (tuple (fun _ => false) (pos 2 true)) = _
      simp [tuple_true, label, Function.update_of_ne]
  rw [he, pf_smul]
  simp

lemma test_form : test (⇑form) ≠ 0 := by
  classical
  unfold test
  rw [Finset.sum_eq_single (fun _ => false)]
  · simpa [score, form_at_zero] using pf_H_ne
  · intro s _ h
    rw [form_at s h,mul_zero]
  · simp
end OrthogonalCounterexample

open OrthogonalCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172897.main) := by
  intro h
  exact test_form (test_span _ (h G 6 form form_inv))


