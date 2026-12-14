-- Upstream: statements/mo-335006.lean (declaration OMA.S_mo_335006.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_335006
import Mathlib

open OMA.S_mo_335006

namespace SB335006

variable {q : Nat}

lemma fin_ext_cast {x y : Fin q} (h : ((x.val : Nat) : ZMod q) = (y.val : ZMod q)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h)

lemma ext' {g h : AffElem q} (h1 : g.a = h.a) (h2 : g.b = h.b) : g = h := by
  obtain ⟨a, b, ha⟩ := g
  obtain ⟨a', b', ha'⟩ := h
  simp only at h1 h2
  subst h1; subst h2; rfl

lemma mul_a (hq : q.Prime) (g h : AffElem q) :
    (((affMul hq g h).a.val : Nat) : ZMod q) = (g.a.val : ZMod q) * (h.a.val : ZMod q) := by
  show (((g.a.val * h.a.val) % q : Nat) : ZMod q) = _
  rw [ZMod.natCast_mod]; push_cast; rfl

lemma mul_b (hq : q.Prime) (g h : AffElem q) :
    (((affMul hq g h).b.val : Nat) : ZMod q) =
      (g.a.val : ZMod q) * (h.b.val : ZMod q) + (g.b.val : ZMod q) := by
  show (((g.a.val * h.b.val + g.b.val) % q : Nat) : ZMod q) = _
  rw [ZMod.natCast_mod]; push_cast; rfl

lemma a_ne (g : AffElem q) : ((g.a.val : Nat) : ZMod q) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact g.ha (Nat.eq_zero_of_dvd_of_lt h g.a.isLt)

lemma isTrans_iff (hq : q.Prime) (g : AffElem q) :
    IsTranslation g ↔ ((g.a.val : Nat) : ZMod q) = 1 := by
  unfold IsTranslation
  constructor
  · intro h; rw [h]; simp
  · intro h
    have : ((g.a.val : Nat) : ZMod q) = ((1 : Nat) : ZMod q) := by rw [h]; simp
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt g.a.isLt, Nat.mod_eq_of_lt hq.one_lt] at this
    exact this

lemma comm_trans (hq : q.Prime) (k : AffElem q) (hk : IsCommutator hq k) : IsTranslation k := by
  haveI := Fact.mk hq
  obtain ⟨g, h, e⟩ := hk
  have h1 := congrArg (fun x : AffElem q => ((x.a.val : Nat) : ZMod q)) e
  simp only [mul_a] at h1
  rw [isTrans_iff hq]
  have h2 : ((k.a.val : Nat) : ZMod q) * (((g.a.val : Nat) : ZMod q) * ((h.a.val : Nat) : ZMod q)) =
      1 * (((g.a.val : Nat) : ZMod q) * ((h.a.val : Nat) : ZMod q)) := by
    linear_combination -h1
  exact mul_right_cancel₀ (mul_ne_zero (a_ne g) (a_ne h)) h2

lemma inComm_trans (hq : q.Prime) (g : AffElem q) (h : InCommSubgroup hq g) : IsTranslation g := by
  induction h with
  | one => rfl
  | of_comm hk => exact comm_trans hq _ hk
  | mul _ _ ih1 ih2 =>
    rw [isTrans_iff hq] at ih1 ih2 ⊢
    rw [mul_a, ih1, ih2, one_mul]

lemma trans_comm (hq : q.Prime) (hodd : q % 2 = 1) (g : AffElem q) (hg : IsTranslation g) :
    IsCommutator hq g := by
  have hq3 : 2 < q := by have := hq.two_le; omega
  refine ⟨⟨⟨2, hq3⟩, ⟨0, hq.pos⟩, by norm_num⟩, ⟨⟨1, hq.one_lt⟩, g.b, by norm_num⟩, ?_⟩
  rw [isTrans_iff hq] at hg
  apply ext'
  · apply fin_ext_cast
    simp only [mul_a, hg]
    push_cast; ring
  · apply fin_ext_cast
    simp only [mul_a, mul_b, hg]
    push_cast; ring

lemma part1 : Part1 := by
  intro q hq hodd g
  exact ⟨⟨inComm_trans hq g, fun h => InCommSubgroup.of_comm (trans_comm hq hodd g h)⟩,
    trans_comm hq hodd g⟩

lemma act_cast (hq : q.Prime) (g : AffElem q) (x : Fin q) :
    (((affAct hq g x).val : Nat) : ZMod q) =
      (g.a.val : ZMod q) * (x.val : ZMod q) + (g.b.val : ZMod q) := by
  show (((g.a.val * x.val + g.b.val) % q : Nat) : ZMod q) = _
  rw [ZMod.natCast_mod]; push_cast; rfl

lemma iter_cast (hq : q.Prime) (g : AffElem q) (hg : ((g.a.val : Nat) : ZMod q) = 1) (x : Fin q) :
    ∀ n : Nat, (((affActIter hq g n x).val : Nat) : ZMod q) =
      (x.val : ZMod q) + (n : ZMod q) * (g.b.val : ZMod q)
  | 0 => by simp [affActIter]
  | n + 1 => by
    rw [affActIter, act_cast, hg, iter_cast hq g hg x n]
    push_cast; ring

lemma part2 : Part2 := by
  intro q hq hodd g hg hb
  haveI := Fact.mk hq
  have ht := (isTrans_iff hq g).mp (inComm_trans hq g hg)
  have hb' : ((g.b.val : Nat) : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hb (Nat.eq_zero_of_dvd_of_lt h g.b.isLt)
  refine ⟨fun x y => ?_, fun x => ?_, fun x n hn hnq => ?_⟩
  · refine ⟨(((y.val : ZMod q) - x.val) * (g.b.val : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
    apply fin_ext_cast
    rw [iter_cast hq g ht, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hb', mul_one]
    ring
  · apply fin_ext_cast
    rw [iter_cast hq g ht, ZMod.natCast_self, zero_mul, add_zero]
  · intro h
    have h2 : (((affActIter hq g n x).val : Nat) : ZMod q) = ((x.val : Nat) : ZMod q) := by rw [h]
    rw [iter_cast hq g ht] at h2
    have h3 : ((n : Nat) : ZMod q) * (g.b.val : ZMod q) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rw [ZMod.natCast_eq_zero_iff] at h4
      exact absurd (Nat.le_of_dvd hn h4) (by omega)
    · exact hb' h4

lemma sumFinNat_eq : ∀ {r : Nat} (f : Fin r → Nat), sumFinNat f = ∑ i, f i
  | 0, f => by simp [sumFinNat]
  | r + 1, f => by rw [sumFinNat, sumFinNat_eq, Fin.sum_univ_castSucc]

lemma part3 : Part3 := by
  intro q g hq hodd hg
  obtain ⟨t, rfl⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  have e2 : 2 * (h + 1) - 2 = 2 * h := by omega
  have e3 : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
  have e4 : 2 * t / 2 = t := by omega
  simp only [Nat.add_sub_cancel, e2, e3, e4]
  refine ⟨fun gu h1 h2 => ?_, fun r g' e hr hg' he hs h1 => ?_⟩
  · ring_nf at h1 ⊢
    constructor <;> omega
  · have hT : sumFinNat (fun i => e i - 1) + r = sumFinNat e := by
      rw [sumFinNat_eq, sumFinNat_eq]
      have : ∑ i, (e i - 1) + ∑ _i : Fin r, 1 = ∑ i, e i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by have := he i; omega)
      simpa using this
    generalize sumFinNat (fun i => e i - 1) = T at hT h1 ⊢
    rw [hs] at hT
    ring_nf at h1 ⊢
    refine ⟨by omega, by omega, ⟨fun h5 => by omega, fun h5 => by omega⟩, fun h5 => ⟨by omega, by omega, by omega⟩⟩

lemma part4 : Part4 := by
  refine ⟨fun {V W} SV SW pull push q hq hpp => ?_, fun q hq => ?_⟩
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have inv : ∀ v : V, SV.smul ((q : ℚ)⁻¹) (push.toFun (pull.toFun v)) = v := by
      intro v; rw [hpp, SV.smul_smul, inv_mul_cancel₀ hq0, SV.one_smul]
    refine ⟨fun v₁ v₂ h => by rw [← inv v₁, ← inv v₂, h], fun w => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, v = SV.smul ((q : ℚ)⁻¹) (push.toFun w) := ⟨_, rfl⟩
    have hpv : push.toFun (pull.toFun v) = push.toFun w := by
      rw [hpp, hv, SV.smul_smul, mul_inv_cancel₀ hq0, SV.one_smul]
    refine ⟨v, SW.add (SW.neg (pull.toFun v)) w, ?_, ?_, ?_⟩
    · rw [← SW.add_assoc, SW.add_neg, SW.zero_add]
    · rw [push.map_add, push.map_neg, hpv, SV.neg_add]
    · intro v' p' hw hp'
      have hv' : v' = v := by
        have : push.toFun w = push.toFun (pull.toFun v') := by
          rw [hw, push.map_add, hp', SV.add_zero]
        rw [hv, this, inv]
      subst hv'
      refine ⟨rfl, ?_⟩
      rw [hw, ← SW.add_assoc, SW.neg_add, SW.zero_add]
  · refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, fun x => ?_, ⟨0, by omega⟩,
      ⟨1, by omega⟩, ?_, rfl⟩
    · simp [Nat.mul_mod_right]
    · simp [Fin.ext_iff]

end SB335006

theorem OMA.solution : type_of% @OMA.S_mo_335006.main :=
  ⟨SB335006.part1, SB335006.part2, SB335006.part3, SB335006.part4⟩
