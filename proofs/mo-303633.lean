import OMAStatements.S_mo_303633
import Mathlib

/-!
Direct computation.  Applying the differential to `(g, h)` and averaging over `h`,
the first face and the inner faces reproduce (with opposite sign) the corresponding
terms of `d (psi sigma)`; the face multiplying the last entry of `g` with `h` gives,
after the change of variable `h -> g_p h`, the opposite of the last term of
`d (psi sigma)`; and the last face returns `sigma g` itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303633.main := by
  intro G _ _ p σ
  funext g
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : ∀ h : G, (fun i : Fin (p + 1) => Fin.snoc (α := fun _ => G) g h i.succ) =
      Fin.snoc (α := fun _ => G) (fun i : Fin p => g i.succ) h := by
    intro h
    funext k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp
    · rw [Fin.snoc_castSucc]
      exact Fin.snoc_castSucc (α := fun _ => G) h g k'.succ
  have e3 : ∀ h : G, (fun i : Fin (p + 1) => Fin.snoc (α := fun _ => G) g h i.castSucc) = g := by
    intro h
    funext k
    simp
  have e2 : ∀ (i : Fin p) (h : G),
      Fin.contractNth (i.castSucc.castSucc) (· * ·) (Fin.snoc (α := fun _ => G) g h) =
        Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h := by
    intro i h
    have hi := i.isLt
    funext k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · show (if p < i.val then _ else if p = i.val then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega)]
      simp
    · have a1 : Fin.snoc (α := fun _ => G) g h (k'.castSucc.castSucc) = g k'.castSucc :=
        Fin.snoc_castSucc (α := fun _ => G) h g k'.castSucc
      have a2 : Fin.snoc (α := fun _ => G) g h (k'.castSucc.succ) = g k'.succ :=
        Fin.snoc_castSucc (α := fun _ => G) h g k'.succ
      have a3 : Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h k'.castSucc =
          Fin.contractNth i.castSucc (· * ·) g k' :=
        Fin.snoc_castSucc (α := fun _ => G) h _ k'
      rw [a3]
      show (if k'.val < i.val then Fin.snoc (α := fun _ => G) g h (k'.castSucc.castSucc)
        else if k'.val = i.val then
          Fin.snoc (α := fun _ => G) g h (k'.castSucc.castSucc) *
            Fin.snoc (α := fun _ => G) g h (k'.castSucc.succ)
        else Fin.snoc (α := fun _ => G) g h (k'.castSucc.succ)) = _
      rw [a1, a2]
      rfl
  have e4 : ∀ h : G,
      Fin.contractNth ((Fin.last p).castSucc) (· * ·) (Fin.snoc (α := fun _ => G) g h) =
        Fin.snoc (α := fun _ => G) (fun k : Fin p => g k.castSucc) (g (Fin.last p) * h) := by
    intro h
    funext k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · show (if p < p then _ else if p = p then _ else _) = _
      rw [if_neg (lt_irrefl p), if_pos rfl]
      simp
    · show (if k'.val < p then _ else _) = _
      rw [if_pos k'.isLt]
      simp
  have hterm : ∀ h : G,
      OMA.S_mo_303633.cobar G (p + 1) σ (Fin.snoc (α := fun _ => G) g h) =
        σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => g i.succ) h) +
          (∑ i : Fin p, (-1 : ℚ) ^ (((i.castSucc : Fin (p + 1)) : ℕ) + 1) *
              σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h) +
            (-1 : ℚ) ^ (((Fin.last p : Fin (p + 1)) : ℕ) + 1) *
              σ (Fin.snoc (α := fun _ => G) (fun k : Fin p => g k.castSucc) (g (Fin.last p) * h))) +
          (-1 : ℚ) ^ (p + 1 + 1) * σ g := by
    intro h
    show σ (fun i : Fin (p + 1) => Fin.snoc (α := fun _ => G) g h i.succ) +
        ∑ i : Fin (p + 1), (-1 : ℚ) ^ (i.val + 1) *
          σ (Fin.contractNth i.castSucc (· * ·) (Fin.snoc (α := fun _ => G) g h)) +
        (-1 : ℚ) ^ (p + 1 + 1) *
          σ (fun i : Fin (p + 1) => Fin.snoc (α := fun _ => G) g h i.castSucc) = _
    rw [e1 h, e3 h, Fin.sum_univ_castSucc, e4 h]
    simp only [e2]
  have hre : ∑ h : G, (-1 : ℚ) ^ (((Fin.last p : Fin (p + 1)) : ℕ) + 1) *
        σ (Fin.snoc (α := fun _ => G) (fun k : Fin p => g k.castSucc) (g (Fin.last p) * h)) =
      ∑ h : G, (-1 : ℚ) ^ (((Fin.last p : Fin (p + 1)) : ℕ) + 1) *
        σ (Fin.snoc (α := fun _ => G) (fun k : Fin p => g k.castSucc) h) :=
    Fintype.sum_equiv (Equiv.mulLeft (g (Fin.last p))) _ _ (fun h => rfl)
  have hsum : ∑ h : G, OMA.S_mo_303633.cobar G (p + 1) σ (Fin.snoc (α := fun _ => G) g h) =
      ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => g i.succ) h) +
        (∑ i : Fin p, (-1 : ℚ) ^ (((i.castSucc : Fin (p + 1)) : ℕ) + 1) *
            ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h) +
          (-1 : ℚ) ^ (((Fin.last p : Fin (p + 1)) : ℕ) + 1) *
            ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun k : Fin p => g k.castSucc) h)) +
        (Fintype.card G : ℚ) * ((-1 : ℚ) ^ (p + 1 + 1) * σ g) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm, hre]
  have hA : OMA.S_mo_303633.cobar G p (OMA.S_mo_303633.hom G p σ) g =
      (-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
          ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => g i.succ) h) +
        ∑ i : Fin p, (-1 : ℚ) ^ (((i.castSucc : Fin (p + 1)) : ℕ) + 1) *
          ((-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
            ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h)) +
        (-1 : ℚ) ^ (p + 1) * ((-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
          ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun k : Fin p => g k.castSucc) h)) := rfl
  have hB : OMA.S_mo_303633.hom G (p + 1) (OMA.S_mo_303633.cobar G (p + 1) σ) g =
      (-1 : ℚ) ^ (p + 1 + 1) * (1 / (Fintype.card G : ℚ)) *
        ∑ h : G, OMA.S_mo_303633.cobar G (p + 1) σ (Fin.snoc (α := fun _ => G) g h) := rfl
  have hS : ∑ i : Fin p, (-1 : ℚ) ^ (((i.castSucc : Fin (p + 1)) : ℕ) + 1) *
        ((-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
          ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h)) =
      (-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
        ∑ i : Fin p, (-1 : ℚ) ^ (((i.castSucc : Fin (p + 1)) : ℕ) + 1) *
          ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) g) h) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have heL : (-1 : ℚ) ^ (((Fin.last p : Fin (p + 1)) : ℕ) + 1) = (-1 : ℚ) ^ (p + 1) := rfl
  have hw : (-1 : ℚ) ^ (p + 1) * (-1 : ℚ) ^ (p + 1) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨p + 1, rfl⟩
  have hc : 1 / (Fintype.card G : ℚ) * (Fintype.card G : ℚ) = 1 := one_div_mul_cancel hcard
  show OMA.S_mo_303633.cobar G p (OMA.S_mo_303633.hom G p σ) g +
    OMA.S_mo_303633.hom G (p + 1) (OMA.S_mo_303633.cobar G (p + 1) σ) g = σ g
  rw [hA, hB, hsum, hS, heL]
  linear_combination ((1 / (Fintype.card G : ℚ)) * (Fintype.card G : ℚ) * σ g) * hw + (σ g) * hc
