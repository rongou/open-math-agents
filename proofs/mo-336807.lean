-- Upstream: statements/mo-336807.lean (declaration OMA.S_mo_336807.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_336807
import Mathlib

namespace OMA.P336807
open OMA.S_mo_336807

variable {n : Nat}

theorem pext {σ τ : Perm n} (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  have hf : σ.toFun = τ.toFun := funext h
  have hi : σ.invFun = τ.invFun := funext fun x => by
    calc σ.invFun x = τ.invFun (τ.toFun (σ.invFun x)) := (τ.left_inv _).symm
      _ = τ.invFun x := by rw [← hf, σ.right_inv]
  cases σ; cases τ; cases hf; cases hi; rfl

def toE (σ : Perm n) : Equiv.Perm (Fin n) := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩
def ofE (e : Equiv.Perm (Fin n)) : Perm n := ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

theorem toE_mul (σ τ : Perm n) : toE (mulPerm σ τ) = toE σ * toE τ := Equiv.ext fun _ => rfl
theorem toE_inv (σ : Perm n) : toE (invPerm σ) = (toE σ)⁻¹ := Equiv.ext fun _ => rfl
theorem toE_id : toE (idPerm n) = 1 := Equiv.ext fun _ => rfl
theorem toE_ofE (e : Equiv.Perm (Fin n)) : toE (ofE e) = e := Equiv.ext fun _ => rfl

theorem toE_conj (β σ : Perm n) :
    Equiv.Perm.signAux (toE (conjPerm β σ)) = Equiv.Perm.signAux (toE σ) := by
  simp only [conjPerm, toE_mul, toE_inv, Equiv.Perm.signAux_mul, Equiv.Perm.signAux_inv]
  rw [mul_left_comm, Int.units_mul_self, mul_one]

theorem sumAux_eq (h : Fin n → Int) : ∀ (m : Nat) (hm : m ≤ n),
    sumFinAux h m hm = ∑ i : Fin m, h (Fin.castLE hm i)
  | 0, _ => by simp [sumFinAux]
  | m + 1, hm => by rw [sumFinAux, sumAux_eq h m, Fin.sum_univ_castSucc]; rfl

theorem sumFin_eq (h : Fin n → Int) : sumFin h = ∑ i, h i := by
  rw [sumFin, sumAux_eq]; rfl

theorem xor_eq (f : Nat → Bool) : ∀ m, xorNat f m =
    decide ((∏ i ∈ Finset.range m, (if f i then (-1 : ℤˣ) else 1)) = -1)
  | 0 => by simp [xorNat]
  | m + 1 => by
    rw [xorNat, xor_eq f m, Finset.prod_range_succ]
    rcases Int.units_eq_one_or (∏ i ∈ Finset.range m, (if f i then (-1 : ℤˣ) else 1)) with h | h <;>
      rw [h] <;> cases f m <;> simp

theorem ite_units (P : ℤˣ) : (if P = -1 then (-1 : ℤˣ) else 1) = P := by
  rcases Int.units_eq_one_or P with h | h <;> subst h <;> simp

theorem attach_eq (a : Fin n) :
    (Finset.range a).attachFin (fun _ hm => (Finset.mem_range.1 hm).trans a.2) =
      Finset.univ.filter (· < a) := by
  ext b; simp

theorem prod_eq (σ : Perm n) :
    (∏ i : Fin n, ∏ j : Fin n, (if i < j ∧ σ.toFun j < σ.toFun i then (-1 : ℤˣ) else 1)) =
      Equiv.Perm.signAux (toE σ) := by
  rw [Equiv.Perm.signAux, Equiv.Perm.finPairsLT, Finset.prod_sigma, Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [attach_eq, Finset.prod_filter]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hba : b < a
  · have hne : σ.toFun a ≠ σ.toFun b := fun e => by
      have := congrArg σ.invFun e
      rw [σ.left_inv, σ.left_inv] at this
      exact absurd this (ne_of_gt hba)
    have : (σ.toFun a ≤ σ.toFun b) ↔ σ.toFun a < σ.toFun b := ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    simp only [hba, true_and, if_true]
    show _ = if σ.toFun a ≤ σ.toFun b then _ else _
    rw [if_congr this rfl rfl]
  · simp [hba]

theorem permSign_eq (σ : Perm n) : permSign σ = decide (Equiv.Perm.signAux (toE σ) = -1) := by
  rw [← prod_eq]
  unfold permSign
  simp only [xor_eq, Finset.prod_range, decide_eq_true_eq, ite_units]
  congr 2
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp

theorem ev_iff (σ : Perm n) : permSign σ = false ↔ Equiv.Perm.signAux (toE σ) = 1 := by
  rw [permSign_eq]
  rcases Int.units_eq_one_or (Equiv.Perm.signAux (toE σ)) with h | h <;> rw [h] <;> simp

theorem emb_iff (I₁ I₂ : CoreFreeInclusion n) : HasUnitalPlanarEmbedding I₁ I₂ ↔
    ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier, conjPerm β (I₂.act g₂) = I₁.act g₁ := by
  classical
  constructor
  · rintro ⟨β, hβ, -⟩
    refine ⟨β, fun g₂ => ?_⟩
    let f : BoxTensor n n := fun t =>
      if ∃ g₁ : I₁.Carrier, ∀ r, t r = (I₁.act g₁).toFun r then 1 else 0
    have key : ∀ (g : I₁.Carrier) (t : Fin n → Fin n),
        (∃ g₁ : I₁.Carrier, ∀ r, (I₁.act g).toFun (t r) = (I₁.act g₁).toFun r) ↔
          (∃ g₁ : I₁.Carrier, ∀ r, t r = (I₁.act g₁).toFun r) := by
      intro g t
      constructor
      · rintro ⟨g₁, hg₁⟩
        refine ⟨I₁.mul (I₁.inv g) g₁, fun r => ?_⟩
        rw [I₁.act_mul, I₁.act_inv]
        show t r = (I₁.act g).invFun ((I₁.act g₁).toFun r)
        rw [← hg₁ r, (I₁.act g).left_inv]
      · rintro ⟨g₁, hg₁⟩
        refine ⟨I₁.mul g g₁, fun r => ?_⟩
        rw [I₁.act_mul, hg₁ r]; rfl
    have hf : IsInvariantBox I₁ f := by
      intro g t
      simp only [f, key]
    have h2 : f (fun r => β.invFun ((I₂.act g₂).toFun (β.toFun r))) =
        f (fun r => β.invFun (β.toFun r)) := hβ n f hf g₂ (fun r => β.toFun r)
    have h1 : f (fun r => β.invFun (β.toFun r)) = 1 :=
      if_pos ⟨I₁.one, fun r => by rw [I₁.act_one]; exact β.left_inv r⟩
    rw [h1] at h2
    by_cases hc : ∃ g₁ : I₁.Carrier, ∀ r,
        β.invFun ((I₂.act g₂).toFun (β.toFun r)) = (I₁.act g₁).toFun r
    · obtain ⟨g₁, hg₁⟩ := hc
      exact ⟨g₁, pext hg₁⟩
    · rw [show f _ = 0 from if_neg hc] at h2
      exact absurd h2 (by norm_num)
  · rintro ⟨β, hβ⟩
    have hl := β.left_inv
    have hr := β.right_inv
    refine ⟨β, ?_, ?_, fun k => rfl, fun k f g => rfl, fun k f g => rfl, ?_, ?_⟩
    · intro k f hf g₂ t
      obtain ⟨g₁, hg₁⟩ := hβ g₂
      have hx : ∀ x, β.invFun ((I₂.act g₂).toFun x) = (I₁.act g₁).toFun (β.invFun x) := fun x => by
        have h' : β.invFun ((I₂.act g₂).toFun (β.toFun (β.invFun x))) =
            (I₁.act g₁).toFun (β.invFun x) := congrArg (fun p : Perm n => p.toFun (β.invFun x)) hg₁
        rwa [hr] at h'
      simp only [transportBox, hx]
      exact hf g₁ _
    · intro k f g h
      funext t
      have := congrFun h (fun r => β.toFun (t r))
      simp only [transportBox, hl] at this
      exact this
    · intro k r₁ r₂
      funext t
      simp only [transportBox, deltaBox]
      by_cases h : t r₁ = t r₂
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg (fun e => h (by rw [← hr (t r₁), e, hr]))]
    · intro f g
      funext t
      simp only [transportBox, contractBox2, sumFin_eq]
      refine (Fintype.sum_equiv (toE β).symm _ _ fun z => ?_).symm
      simp only [apply_ite β.invFun]
      rfl

def altInc (n : Nat) : CoreFreeInclusion n where
  Carrier := AltPerm n
  one := ⟨idPerm n, (ev_iff _).2 (by rw [toE_id, Equiv.Perm.signAux_one])⟩
  mul a b := ⟨mulPerm a.1 b.1, (ev_iff _).2 (by
    rw [toE_mul, Equiv.Perm.signAux_mul, (ev_iff _).1 a.2, (ev_iff _).1 b.2, one_mul])⟩
  inv a := ⟨invPerm a.1, (ev_iff _).2 (by rw [toE_inv, Equiv.Perm.signAux_inv, (ev_iff _).1 a.2])⟩
  act a := a.1
  act_one := rfl
  act_mul _ _ := rfl
  act_inv _ := rfl
  faithful _ _ h := Subtype.ext h

theorem sol : type_of% @OMA.S_mo_336807.main := by
  intro n
  refine ⟨emb_iff, fun x y => ⟨ofE (Equiv.swap x y), Equiv.swap_apply_left x y⟩,
    fun I => ⟨(emb_iff _ _).2 ⟨idPerm n, fun g₂ => ⟨conjPerm (idPerm n) (I.act g₂), rfl⟩⟩, ?_⟩,
    altInc n, ⟨rfl, fun g => rfl⟩, ?_, ?_, ?_⟩
  · rw [emb_iff]
    constructor
    · rintro ⟨β, h⟩ σ
      obtain ⟨g, hg⟩ := h (conjPerm (invPerm β) σ)
      refine ⟨g, hg.symm.trans (pext fun x => ?_)⟩
      show β.invFun (β.toFun (σ.toFun (β.invFun (β.toFun x)))) = σ.toFun x
      rw [β.left_inv, β.left_inv]
    · intro h
      exact ⟨idPerm n, fun g₂ => (h _).imp fun g hg => hg.symm⟩
  · intro hn x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨(altInc n).one, rfl⟩
    · obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
        by_contra hc
        push_neg at hc
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x, y} := fun z _ => by
          by_cases h : z = x
          · simp [h]
          · simp [hc z h]
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at h3
        have h4 := Finset.card_le_two (a := x) (b := y)
        omega
      refine ⟨⟨ofE (Equiv.swap x z * Equiv.swap x y), (ev_iff _).2 ?_⟩, ?_⟩
      · rw [toE_ofE, Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap (Ne.symm hzx),
          Equiv.Perm.signAux_swap hxy]
        simp
      · show (Equiv.swap x z * Equiv.swap x y) x = y
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm hzy)]
  · intro I
    rw [emb_iff]
    constructor
    · rintro ⟨β, h⟩ g
      obtain ⟨a, ha⟩ := h g
      rw [ev_iff, ← toE_conj β, ha]
      exact (ev_iff _).1 a.2
    · intro h
      exact ⟨idPerm n, fun g₂ => ⟨⟨conjPerm (idPerm n) (I.act g₂),
        (ev_iff _).2 (by rw [toE_conj]; exact (ev_iff _).1 (h g₂))⟩, rfl⟩⟩
  · intro hn h
    rw [emb_iff] at h
    obtain ⟨β, h⟩ := h
    let s : Perm n := ofE (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    obtain ⟨a, ha⟩ := h s
    have h1 := (ev_iff _).1 a.2
    have h2 := toE_conj β ((symInclusion n).act s)
    rw [ha] at h2
    change Equiv.Perm.signAux (toE a.1) = Equiv.Perm.signAux (toE s) at h2
    rw [toE_ofE, Equiv.Perm.signAux_swap (by simp [Fin.ext_iff]), h1] at h2
    exact absurd h2 (by decide)

end OMA.P336807

theorem OMA.solution : type_of% @OMA.S_mo_336807.main := OMA.P336807.sol
