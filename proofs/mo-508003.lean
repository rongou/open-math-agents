import OMAStatements.S_mo_508003

open FirstOrder

namespace CantorOmit

abbrev C := ℕ → Bool
def z0 : C := fun _ => false
def pref (n : ℕ) (x y : C) : Prop := ∀ i < n, x i = y i
def rel (k : ℕ) {n : ℕ} (x : Fin n → C) : Prop := ∀ i j, pref k (x i) (x j)
def L : Language := { Functions := fun _ => Empty, Relations := fun _ => ℕ }

instance cStr : L.Structure C where
  funMap f := Empty.elim f
  RelMap k x := rel k x

abbrev punct (z : C) := {x : C // x ≠ z}

instance punctStr (z : C) : L.Structure (punct z) where
  funMap f := Empty.elim f
  RelMap k x := rel k (Subtype.val ∘ x)

theorem funCount : Countable (Σ n : ℕ, L.Functions n) := by
  change Countable (Σ _ : ℕ, Empty)
  infer_instance

theorem relCount : Countable (Σ n : ℕ, L.Relations n) := by
  change Countable (Σ _ : ℕ, ℕ)
  infer_instance

def sub (z : C) : L.Substructure C where
  carrier := {x | x ≠ z}
  fun_mem f := Empty.elim f

theorem pref_succ (n : ℕ) (x y : C) :
    pref (n+1) x y ↔ pref n x y ∧ x n = y n := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · rintro ⟨h, h'⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h i hi
    · exact h'

instance prefDec (n : ℕ) (x y : C) : Decidable (pref n x y) :=
  decidable_of_iff (∀ j : Fin n, x j = y j)
    ⟨fun h i hi => h ⟨i, hi⟩, fun h j => h j j.isLt⟩

def twist (z w x : C) (i : ℕ) : Bool :=
  if pref i x z then (x i ^^ z i) ^^ w i else x i

theorem twist_pref (z w x y : C) (n : ℕ) :
    pref n (twist z w x) (twist z w y) ↔ pref n x y := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref_succ, pref_succ, ih]
    refine and_congr_right (fun h => ?_)
    have he : pref n x z ↔ pref n y z := by
      constructor <;> intro hh i hi
      · exact (h i hi).symm.trans (hh i hi)
      · exact (h i hi).trans (hh i hi)
    simp only [twist, he]
    split
    · generalize x n = a; generalize y n = b
      generalize z n = c; generalize w n = d
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    · rfl

theorem twist_self (z w : C) : twist z w z = w := by
  funext i
  have h : pref i z z := fun _ _ => rfl
  simp [twist, h]

theorem twist_inv (z w x : C) : twist w z (twist z w x) = x := by
  funext i
  have h : pref i (twist z w x) w ↔ pref i x z := by
    simpa only [twist_self] using twist_pref z w x z i
  by_cases hp : pref i x z
  · rw [twist, if_pos (h.mpr hp), twist, if_pos hp]
    generalize x i = a; generalize z i = b; generalize w i = c
    cases a <;> cases b <;> cases c <;> decide
  · rw [twist, if_neg (fun ht => hp (h.mp ht)), twist, if_neg hp]

theorem twist_ne (z w : C) {x : C} (hx : x ≠ z) : twist z w x ≠ w := by
  intro he
  apply hx
  rw [← twist_inv z w x, he, twist_self]

def twistIso (z w : C) : L.Equiv C C where
  toEquiv := ⟨twist z w, twist w z, twist_inv z w, twist_inv w z⟩
  map_fun' f := Empty.elim f
  map_rel' k x := by
    change (∀ i j, pref k (twist z w (x i)) (twist z w (x j))) ↔ (∀ i j, pref k (x i) (x j))
    exact ⟨fun h i j => (twist_pref z w _ _ k).mp (h i j),
      fun h i j => (twist_pref z w _ _ k).mpr (h i j)⟩

theorem exists_mismatch {x z : C} (h : x ≠ z) : ∃ k, x k ≠ z k := by
  classical
  by_contra! hh
  exact h (funext hh)

def puncture (z : C) : L.ElementarySubstructure C := by
  classical
  letI : Inhabited (Empty → C) := Unique.instInhabited
  apply (sub z).toElementarySubstructure
  intro n φ x a ha
  change φ.Realize default (Fin.snoc (Subtype.val ∘ x) a) at ha
  by_cases hz : a = z
  · subst a
    have hx : ∀ j : Fin n, ∃ k, (x j).val k ≠ z k :=
      fun j => exists_mismatch (x j).property
    choose d hd using hx
    let k := Finset.univ.sup d + 1
    let w : C := Function.update z k (!(z k))
    have hw : w ≠ z := by
      intro h
      have hh := congrFun h k
      simpa [w] using hh
    have hfix (j : Fin n) : twist z w (x j).val = (x j).val := by
      funext i
      by_cases hi : i = k
      · subst i
        have hlt : d j < k := Nat.lt_succ_of_le (Finset.le_sup (f := d) (Finset.mem_univ j))
        have hn : ¬ pref k (x j).val z := fun h => hd j (h (d j) hlt)
        simp [twist, hn]
      · simp [twist, w, Function.update_of_ne hi]
    refine ⟨⟨w, hw⟩, ?_⟩
    have heq : (twistIso z w) ∘ Fin.snoc (Subtype.val ∘ x) z =
        Fin.snoc (Subtype.val ∘ x) w := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last]
        exact twist_self z w
      · rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hfix j
    have hh := ((twistIso z w).toElementaryEmbedding.map_boundedFormula φ
      (default : Empty → C) (Fin.snoc (Subtype.val ∘ x) z)).mpr ha
    change φ.Realize ((twistIso z w) ∘ default) ((twistIso z w) ∘ _) at hh
    have he : (twistIso z w) ∘ (default : Empty → C) = default := Subsingleton.elim _ _
    rw [he, heq] at hh
    exact hh
  · exact ⟨⟨a, hz⟩, ha⟩

def T : L.ElementarySubstructure (punct z0) := ⊤

def localIso (z : C) : L.Equiv (puncture z) T where
  toEquiv :=
    { toFun := fun x => ⟨⟨twist z z0 x.val, twist_ne z z0 x.property⟩, trivial⟩
      invFun := fun y => ⟨twist z0 z y.val.val, twist_ne z0 z y.val.property⟩
      left_inv := fun x => Subtype.ext (twist_inv z z0 x.val)
      right_inv := fun y => Subtype.ext (Subtype.ext (twist_inv z0 z y.val.val)) }
  map_fun' f := Empty.elim f
  map_rel' k x := by
    change (∀ i j, pref k (twist z z0 (x i).val) (twist z z0 (x j).val)) ↔
      (∀ i j, pref k (x i).val (x j).val)
    exact ⟨fun h i j => (twist_pref z z0 _ _ k).mp (h i j),
      fun h i j => (twist_pref z z0 _ _ k).mpr (h i j)⟩

def close (x y : C) : Prop := ∃ k : ℕ, ∀ i ≥ k, x i = y i

theorem twist_close (z w : C) {x : C} (hx : x ≠ z) : close x (twist z w x) := by
  obtain ⟨k, hk⟩ := exists_mismatch hx
  refine ⟨k + 1, fun i hi => ?_⟩
  have h : ¬pref i x z := fun e => hk (e k (by omega))
  simp [twist, h]

theorem close_count {X : Type} (f : X → C) (hf : Function.Injective f) (x : C) :
    {y : X | close x (f y)}.Countable := by
  let s (k : ℕ) : Set X := {y | ∀ i ≥ k, x i = f y i}
  suffices he : {y : X | close x (f y)} = ⋃ k, s k by
    rw [he]
    apply Set.countable_iUnion
    intro k
    apply Function.Injective.countable (f := fun (y : s k) (j : Fin k) => f y.val j)
    intro y z hyz
    apply Subtype.ext
    apply hf
    funext i
    by_cases hi : i < k
    · exact congrFun hyz ⟨i, hi⟩
    · exact (y.property i (by omega)).symm.trans (z.property i (by omega))
  ext y
  rw [Set.mem_iUnion]
  rfl

def prepend (x : C) : punct z0 :=
  ⟨fun n => Nat.casesOn n true x, fun h => by have hh := congrFun h 0; contradiction⟩

theorem punct_card : Cardinal.mk (punct z0) = Cardinal.mk C := by
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective Subtype.val_injective
  · apply Cardinal.mk_le_of_injective (f := prepend)
    intro x y h
    funext n
    exact congrFun (congrArg Subtype.val h) (n+1)

def spike (n : ℕ) : punct z0 :=
  ⟨fun i => decide (i = n), by
    intro h
    have hh := congrFun h n
    simpa [z0] using hh⟩

theorem spike_pref {k n : ℕ} (h : k ≤ n) : pref k (spike n).val z0 := by
  intro i hi
  have hh : i ≠ n := by omega
  simp [spike, z0, hh]

theorem rel_pair (k : ℕ) (x y : C) : rel k ![x,y] ↔ pref k x y := by
  constructor
  · intro h
    simpa using h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j
    · intro a ha; rfl
    · exact h
    · exact fun a ha => (h a ha).symm
    · intro a ha; rfl

theorem map_pref (e : L.Equiv C (punct z0)) (k : ℕ) (x y : C) :
    pref k (e x).val (e y).val ↔ pref k x y := by
  have h := e.map_rel (n := 2) k ![x,y]
  change rel k (Subtype.val ∘ (e ∘ ![x,y])) ↔ rel k ![x,y] at h
  have hh : (Subtype.val ∘ (e ∘ ![x,y])) = ![(e x).val,(e y).val] := by
    funext i
    fin_cases i <;> rfl
  rwa [hh, rel_pair, rel_pair] at h

theorem no_iso : ¬ Nonempty (L.Equiv C (punct z0)) := by
  rintro ⟨e⟩
  let b (n : ℕ) : C := e.symm (spike n)
  have hb (n : ℕ) : e (b n) = spike n := e.apply_symm_apply _
  let x : C := fun i => b (i+1) i
  have hx (k : ℕ) : pref k x (b k) := by
    intro i hi
    have h : pref (i+1) (b (i+1)) (b k) := by
      apply (map_pref e _ _ _).mp
      rw [hb, hb]
      intro j hj
      exact (spike_pref (Nat.le_refl (i+1)) j hj).trans
        ((spike_pref (show i+1 ≤ k by omega) j hj).symm)
    exact h i (Nat.lt_succ_self i)
  apply (e x).property
  funext i
  have h := (map_pref e (i+1) x (b (i+1))).mpr (hx (i+1))
  rw [hb] at h
  exact (h i (Nat.lt_succ_self i)).trans (spike_pref (Nat.le_refl (i+1)) i (Nat.lt_succ_self i))

end CantorOmit

open CantorOmit

theorem OMA.solution : type_of% @OMA.S_mo_508003.main := by
  classical
  refine ⟨L, C, punct z0, cStr, punctStr z0, funCount, relCount, rfl, punct_card, ?_, no_iso⟩
  refine ⟨fun x => {y | close x y.val}, fun y => {x | close y.val x}, ?_, ?_, ?_⟩
  · exact fun x => close_count Subtype.val Subtype.val_injective x
  · exact fun y => close_count id Function.injective_id y.val
  · intro A B hA _
    have hz : ∃ z : C, z ∉ A := by
      by_contra! h
      have hle := Cardinal.mk_le_of_injective (f := fun x : C => (⟨x, h x⟩ : A))
        (fun x y hp => congrArg Subtype.val hp)
      exact (not_le_of_gt hA) hle
    obtain ⟨z, hz⟩ := hz
    refine ⟨puncture z, T, ?_, ?_, localIso z, ?_, ?_⟩
    · intro x hx
      change x ≠ z
      rintro rfl
      exact hz hx
    · intro y hy
      exact Language.ElementarySubstructure.mem_top y
    · intro x
      exact twist_close z z0 x.property
    · intro y
      exact twist_close z0 z y.val.property
