import OMAStatements.S_mo_275186

open OMA.S_mo_275186

abbrev Config {w : ℕ} (h : ℕ) (a : Mask w) := {f : Rows w h // independent h a f}

def split {w h : ℕ} (a : Mask w) :
    Config (h+1) a ≃ Σ b : Mask w, ({s : Mask w // rowOK a s b} × Config h b) where
  toFun f := ⟨(f.val 0).2,⟨(f.val 0).1,f.property.1⟩,⟨Fin.tail f.val,f.property.2⟩⟩
  invFun
    | ⟨b,⟨s,hs⟩,⟨rest,hr⟩⟩ => ⟨Fin.cons (s,b) rest, by simpa [independent] using And.intro hs hr⟩
  left_inv f := Subtype.ext (Fin.cons_self_tail f.val)
  right_inv := by
    rintro ⟨b,⟨s,hs⟩,⟨rest,hr⟩⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      rfl

theorem count {w : ℕ} (h : ℕ) (a : Mask w) :
    Nat.card (Config h a) = (transfer w ^ h) a ∅ := by
  classical
  induction h generalizing a with
  | zero =>
    by_cases ha : a = ∅
    · subst a
      haveI : Unique (Config 0 (∅ : Mask w)) :=
        ⟨⟨⟨Fin.elim0,rfl⟩⟩,fun _ => Subsingleton.elim _ _⟩
      simp
    · haveI : IsEmpty (Config 0 a) := ⟨fun f => ha f.property⟩
      simp [ha, Matrix.one_apply]
  | succ h ih =>
    rw [Nat.card_congr (split a), Nat.card_sigma, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Nat.card_prod, ih]
    rfl

def index (s : Mask 4) : ℕ := ∑ i ∈ s, 2 ^ i.val

instance (a s b : Mask 4) : Decidable (rowOK a s b) := by
  unfold rowOK
  infer_instance

def entry (a b : Mask 4) := (Finset.univ.filter fun s => rowOK a s b).card

theorem entry_eq (a b : Mask 4) : transfer 4 a b = entry a b := by
  unfold transfer entry
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset _ (fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

def table (xs : List ℕ) (a : Mask 4) : ℕ := xs.getD (index a) 0

def v0 := table [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def v1 := table [5, 3, 2, 2, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1]

def v2 := table [71, 32, 27, 17, 27, 11, 13, 8, 32, 15, 11, 7, 17, 7, 8, 5]

def v3 := table [823, 407, 315, 218, 315, 141, 150, 103, 407, 209, 141, 98, 218, 98, 103, 71]

def v4 := table [10012, 4840, 3848, 2586, 3848, 1686, 1846, 1230, 4840, 2426, 1686, 1138, 2586, 1138, 1230, 823]

def v5 := table [120465, 58608, 46228, 31298, 46228, 20386, 22118, 14852, 58608, 29566, 20386, 13860, 31298, 13860, 14852, 10012]

def v6 := table [1453535, 705949, 558092, 377064, 558092, 245687, 267247, 179073, 705949, 355504, 245687, 166693, 377064, 166693, 179073, 120465]

theorem advance (h : ℕ) (v u : Mask 4 → ℕ)
    (hv : ∀ a, (transfer 4 ^ h) a ∅ = v a)
    (hu : ∀ a, ∑ b, entry a b * v b = u a) (a : Mask 4) :
    (transfer 4 ^ (h+1)) a ∅ = u a := by
  rw [pow_succ', Matrix.mul_apply]
  simpa only [entry_eq,hv] using hu a

set_option maxRecDepth 8192 in
theorem value : (transfer 4 ^ 6) ∅ ∅ = 1453535 := by
  have h0 (a : Mask 4) : (transfer 4 ^ 0) a ∅ = v0 a := by
    rw [pow_zero, Matrix.one_apply]
    exact (by decide : ∀ i : Mask 4, (if i = ∅ then 1 else 0) = v0 i) a
  have h1 := advance 0 v0 v1 h0 (by decide)
  have h2 := advance 1 v1 v2 h1 (by decide)
  have h3 := advance 2 v2 v3 h2 (by decide)
  have h4 := advance 3 v3 v4 h3 (by decide)
  have h5 := advance 4 v4 v5 h4 (by decide)
  have h6 := advance 5 v5 v6 h5 (by decide)
  exact (h6 ∅).trans (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_275186.main :=
  ⟨fun w h => count h (∅ : Mask w), (count 6 (∅ : Mask 4)).trans value⟩
