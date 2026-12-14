import OMAStatements.S_mo_421395

open OMA.S_mo_421395

private lemma strictMono_add_le {k n : ℕ} {g : Fin k → Fin n} (hg : StrictMono g) :
    ∀ (m : ℕ) (i j : Fin k), i.val + m = j.val → (g i).val + m ≤ (g j).val := by
  intro m
  induction m with
  | zero =>
    intro i j hij
    have heq : i = j := Fin.ext (by omega)
    subst heq
    omega
  | succ m ih =>
    intro i j hij
    let j' : Fin k := ⟨i.val + m, by omega⟩
    have h1 : (g i).val + m ≤ (g j').val := ih i j' rfl
    have hlt : j' < j := by
      simp only [Fin.lt_def, j']
      omega
    have h2 : (g j').val < (g j).val := hg hlt
    omega

private lemma strictMono_eq_of_image_eq {k n : ℕ} {f g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext i
  suffices ∀ m (j : Fin k), j.val = m → f j = g j from this i.val i rfl
  intro m
  induction m using Nat.strongRec with
  | ind m ih =>
    intro j hj
    rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
    · have hmem : f j ∈ Finset.univ.image g := by
        rw [← himg]
        exact Finset.mem_image_of_mem f (Finset.mem_univ j)
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      have hrlt : r < j := hg.lt_iff_lt.mp (by rwa [hr])
      have hfr : f r = g r := ih r.val (by omega) r rfl
      have hfeq : f r = f j := hfr.trans hr
      exact absurd (hf.injective hfeq) hrlt.ne
    · exact heq
    · have hmem : g j ∈ Finset.univ.image f := by
        rw [himg]
        exact Finset.mem_image_of_mem g (Finset.mem_univ j)
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      have hrlt : r < j := hf.lt_iff_lt.mp (by rwa [hr])
      have hfr : f r = g r := ih r.val (by omega) r rfl
      have hgeq : g r = g j := hfr.symm.trans hr
      exact absurd (hg.injective hgeq) hrlt.ne

private lemma young_func_strictMono {k n : ℕ} (hkn : k ≤ n)
    (lam : {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}) :
    StrictMono (fun i : Fin k => (⟨lam.1 (Fin.rev i) + i.val, by
      have h1 := lam.2.1 (Fin.rev i); omega⟩ : Fin n)) := by
  intro i j hij
  simp only [Fin.lt_def]
  have hrev : Fin.rev j ≤ Fin.rev i := by
    simp only [Fin.le_def, Fin.val_rev]
    omega
  have hle : lam.1 (Fin.rev i) ≤ lam.1 (Fin.rev j) := lam.2.2 hrev
  omega

theorem OMA.solution : type_of% @OMA.S_mo_421395.main := by
  intro k n hkn
  constructor
  · constructor
    · intro lam1 lam2 heq
      have himg : Finset.univ.image (fun i : Fin k => (⟨lam1.1 (Fin.rev i) + i.val, by
            have h1 := lam1.2.1 (Fin.rev i); omega⟩ : Fin n)) =
          Finset.univ.image (fun i : Fin k => (⟨lam2.1 (Fin.rev i) + i.val, by
            have h1 := lam2.2.1 (Fin.rev i); omega⟩ : Fin n)) :=
        congrArg Subtype.val heq
      have hfeq := strictMono_eq_of_image_eq (young_func_strictMono hkn lam1)
        (young_func_strictMono hkn lam2) himg
      apply Subtype.ext
      funext i
      have hi := congrArg (fun f => (f (Fin.rev i)).val) hfeq
      simp only [Fin.rev_rev] at hi
      omega
    · rintro ⟨S, hS⟩
      let e : Fin k ↪o Fin n := S.orderEmbOfFin hS
      let g : Fin k → Fin n := fun i => e i
      have hg : StrictMono g := e.strictMono
      have hge_idx : ∀ i : Fin k, i.val ≤ (g i).val := by
        intro i
        have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
        have h := strictMono_add_le hg i.val ⟨0, hk⟩ i (by simp)
        omega
      have hle_top : ∀ i : Fin k, (g i).val - i.val ≤ n - k := by
        intro i
        have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
        let last : Fin k := ⟨k - 1, by omega⟩
        have h := strictMono_add_le hg (k - 1 - i.val) i last (by simp [last]; omega)
        have hlast : (g last).val < n := (g last).isLt
        omega
      let l : Fin k → ℕ := fun i => (g (Fin.rev i)).val - (Fin.rev i).val
      have hl_le : ∀ i : Fin k, l i ≤ n - k := fun i => hle_top (Fin.rev i)
      have hl_anti : Antitone l := by
        intro i j hij
        have hrev : Fin.rev j ≤ Fin.rev i := by
          simp only [Fin.le_def, Fin.val_rev]
          omega
        have h := strictMono_add_le hg ((Fin.rev i).val - (Fin.rev j).val) (Fin.rev j) (Fin.rev i)
          (by omega)
        have h1 := hge_idx (Fin.rev j)
        have h2 := hge_idx (Fin.rev i)
        dsimp only [l]
        omega
      refine ⟨⟨l, hl_le, hl_anti⟩, Subtype.ext ?_⟩
      change Finset.univ.image (fun i : Fin k => (⟨l (Fin.rev i) + i.val, _⟩ : Fin n)) = S
      have hfun : (fun i : Fin k => (⟨l (Fin.rev i) + i.val, by
            have h1 := hl_le (Fin.rev i); omega⟩ : Fin n)) = g := by
        funext i
        apply Fin.ext
        have h1 := hge_idx i
        simp only [l, Fin.rev_rev]
        omega
      rw [hfun]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, g, e]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S hS i
      · intro hx
        have hrange := Finset.range_orderEmbOfFin S hS
        have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [hrange]
          exact hx
        exact hx'
  · rw [Finset.card_powersetCard, Finset.card_fin]
