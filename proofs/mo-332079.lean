import OMAStatements.S_mo_332079

open OMA.S_mo_332079
open Polynomial
open scoped BigOperators

private theorem offCard (d : ℕ) : Fintype.card (OffLine d) = (d+1).choose 2 := by
  simp only [OffLine, Fintype.card_sigma, Fintype.card_fin]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    rw [Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right]

private theorem kerDim (K : Type) [Field K] (s : Finset K) (b : ℕ)
    [Module.Finite K (degreeLT K b)] :
    Module.finrank K (LinearMap.ker (evalPoints K s b)) = b - s.card := by
  classical
  let e := Lagrange.funEquivDegreeLT (s := s) (v := id) (fun _ _ _ _ h => h)
  have hd : Module.finrank K (degreeLT K b) = b :=
    (degreeLTEquiv K b).finrank_eq.trans (by simp)
  by_cases hb : b ≤ s.card
  · have hi : Function.Injective (evalPoints K s b) := by
      intro p q h
      apply Subtype.ext
      have hp := degreeLT_mono hb p.property
      have hq := degreeLT_mono hb q.property
      exact congrArg (fun x : degreeLT K s.card => x.val) (e.injective (show e ⟨p.val, hp⟩ = e ⟨q.val, hq⟩ from h))
    rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot, Nat.sub_eq_zero_of_le hb]
  · have hs : s.card ≤ b := by omega
    have hsur : Function.Surjective (evalPoints K s b) := by
      intro r
      let p := e.symm r
      refine ⟨⟨p.val, degreeLT_mono hs p.property⟩, ?_⟩
      exact e.apply_symm_apply r
    have hr := (evalPoints K s b).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hd] at hr
    omega

theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  intro K _ _ d s infinity
  classical
  let b := d + 1 - infinity.toNat
  haveI : Module.Finite K (degreeLT K b) :=
    Module.Finite.of_surjective (degreeLTEquiv K b).symm.toLinearMap
      (degreeLTEquiv K b).symm.surjective
  have hc : Nat.card (LinearMap.ker (evalPoints K s b)) = Nat.card K ^ (b - s.card) := by
    rw [Module.natCard_eq_pow_finrank (K := K), kerDim]
  have ho : Nat.card (OffLine d) = (d + 1).choose 2 := by
    rw [Nat.card_eq_fintype_card, offCard]
  change Nat.card (Projectivization K ((OffLine d → K) × LinearMap.ker (evalPoints K s b))) = _
  rw [Projectivization.card'', Nat.card_prod, Nat.card_fun, ho, hc, ← pow_add]
  congr 3
  dsimp [b]
  omega
