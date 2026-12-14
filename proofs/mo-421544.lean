import OMAStatements.S_mo_421544
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_421544

def cpNext : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

theorem cantorUnpair_succ (z : Nat) : cantorUnpair (z + 1) = cpNext (cantorUnpair z) := by
  rcases h : cantorUnpair z with ⟨a, b⟩
  cases a <;> simp [cantorUnpair, h, cpNext]

theorem cantorPair_next (p : Nat × Nat) : cantorPair (cpNext p).1 (cpNext p).2 = cantorPair p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
    simp only [cpNext, cantorPair]
    have : (b + 1 + 0) * (b + 1 + 0 + 1) = (0 + b) * (0 + b + 1) + (b + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    omega
  | succ a =>
    simp only [cpNext, cantorPair]
    have : a + (b + 1) = a + 1 + b := by omega
    rw [this]
    omega

theorem pair_unpair (z : Nat) : cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [cantorUnpair_succ, cantorPair_next, ih]

theorem unpair_surj : ∀ v m n, cantorPair m n = v → ∃ z, cantorUnpair z = (m, n) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro m n hv
    cases n with
    | zero =>
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ b =>
        have h := cantorPair_next (0, b)
        simp only [cpNext] at h
        obtain ⟨z, hz⟩ := ih (cantorPair 0 b) (by omega) 0 b rfl
        exact ⟨z + 1, by rw [cantorUnpair_succ, hz]; rfl⟩
    | succ k =>
      have h := cantorPair_next (m + 1, k)
      simp only [cpNext] at h
      obtain ⟨z, hz⟩ := ih (cantorPair (m + 1) k) (by omega) (m + 1) k rfl
      exact ⟨z + 1, by rw [cantorUnpair_succ, hz]; rfl⟩

theorem unpair_pair (m n : Nat) : cantorUnpair (cantorPair m n) = (m, n) := by
  obtain ⟨z, hz⟩ := unpair_surj _ m n rfl
  have := pair_unpair z
  rw [hz] at this
  simp only at this
  rw [this, hz]

theorem pair_inj {a b c d : Nat} (h : cantorPair a b = cantorPair c d) : a = c ∧ b = d := by
  have h1 := unpair_pair a b
  rw [h, unpair_pair] at h1
  simp only [Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

theorem subst_lemma (M : Type) (E : M → M → Prop) (φ : SetFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M),
      Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ with
  | mem i j => intro σ ρ; rfl
  | eq i j => intro σ ρ; rfl
  | neg φ ih => intro σ ρ; simp only [substVar, Sat]; rw [ih]
  | imp φ ψ ih1 ih2 => intro σ ρ; simp only [substVar, Sat]; rw [ih1, ih2]
  | ex φ ih =>
    intro σ ρ
    simp only [substVar, Sat]
    apply exists_congr
    intro a
    rw [ih]
    have : (fun i => envCons a ρ (liftRenaming σ i)) = envCons a (fun i => ρ (σ i)) := by
      funext i; cases i <;> rfl
    rw [this]

theorem pillar3 (M : Type) (E : M → M → Prop) (natEmb : Nat → M)
    (enumForm : SetFormula) (params : Nat → M)
    (hen : ∀ a : M, ∃ n : Nat, ∀ m : Nat,
        realOfElem E natEmb a m ↔
          Sat M E enumForm (envCons (natEmb n) (envCons (natEmb m) params))) :
    IsDefinableReal M E natEmb
        (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) ∧
      (∀ a : M, ¬ ∀ n : Nat,
        Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
          realOfElem E natEmb a n) ∧
      ¬ IsGapOrdinal M E natEmb := by
  have hdiag : ∀ n, Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
      ¬ Sat M E enumForm (envCons (natEmb n) (envCons (natEmb n) params)) := by
    intro n
    simp only [diagFormula, Sat]
    rw [subst_lemma]
    apply not_congr
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _ | _ | i <;> rfl
  have hdef : IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) :=
    ⟨diagFormula enumForm, params, fun n => Iff.rfl⟩
  have hnot : ∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n := by
    intro a h
    obtain ⟨n, hn⟩ := hen a
    have h1 := h n
    rw [hdiag, hn] at h1
    tauto
  refine ⟨hdef, hnot, ?_⟩
  intro hgap
  obtain ⟨a, ha⟩ := hgap _ hdef
  exact hnot a ha

def fAnd (a b : SetFormula) : SetFormula := .neg (.imp a (.neg b))

theorem sat_fAnd (M : Type) (E : M → M → Prop) (a b : SetFormula) (ρ : Nat → M) :
    Sat M E (fAnd a b) ρ ↔ Sat M E a ρ ∧ Sat M E b ρ := by
  simp only [fAnd, Sat]
  tauto

def enumF (natPred pairForm treeForm : SetFormula) : SetFormula :=
  .ex (.ex (fAnd (substVar natPred (fun i => match i with
      | 0 => 1
      | j + 1 => j + 4))
    (fAnd (substVar natPred (fun i => match i with
      | 0 => 0
      | j + 1 => j + 4))
    (fAnd (substVar pairForm (fun i => match i with
      | 0 => 1
      | 1 => 0
      | 2 => 2
      | j + 3 => j + 4))
    (substVar treeForm (fun i => match i with
      | 0 => 1
      | 1 => 0
      | 2 => 3
      | j + 3 => j + 4))))))

theorem pillar4 (L : ConstructibleLevel) (hgap : IsGapOrdinal L.M L.E L.natEmb)
    (x : L.M) (hwo : IsRealWellOrder (realOfElem L.E L.natEmb x))
    (emb : StageOrderEmbedding L.Stage L.stageLt (realOfElem L.E L.natEmb x)) : False := by
  obtain ⟨treeForm, htree⟩ := L.treeCoding x hwo emb
  have key : ∀ a : L.M, ∃ n : Nat, ∀ m : Nat,
      realOfElem L.E L.natEmb a m ↔
        Sat L.M L.E (enumF L.natPred L.pairForm treeForm)
          (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) := by
    intro a
    obtain ⟨e0, he0⟩ := htree a
    refine ⟨cantorPair (emb.toFun (L.stageOf a)) e0, fun m => ?_⟩
    rw [he0]
    simp only [enumF, Sat, sat_fAnd, subst_lemma]
    constructor
    · intro h
      refine ⟨L.natEmb (emb.toFun (L.stageOf a)), L.natEmb e0, ?_, ?_, ?_, ?_⟩
      · have := (L.natPred_spec (L.natEmb (emb.toFun (L.stageOf a)))).2 ⟨_, rfl⟩
        convert this using 1; funext i; rcases i with _ | i <;> rfl
      · have := (L.natPred_spec (L.natEmb e0)).2 ⟨_, rfl⟩
        convert this using 1; funext i; rcases i with _ | i <;> rfl
      · have := (L.pairForm_spec (emb.toFun (L.stageOf a)) e0
          (cantorPair (emb.toFun (L.stageOf a)) e0)).2 rfl
        convert this using 1; funext i; rcases i with _ | _ | _ | i <;> rfl
      · convert h using 1; funext i; rcases i with _ | _ | _ | i <;> rfl
    · rintro ⟨k, e, hk, he, hp, ht⟩
      have hk' : ∃ n : Nat, k = L.natEmb n := by
        rw [← L.natPred_spec]
        convert hk using 1; funext i; rcases i with _ | i <;> rfl
      have he' : ∃ n : Nat, e = L.natEmb n := by
        rw [← L.natPred_spec]
        convert he using 1; funext i; rcases i with _ | i <;> rfl
      obtain ⟨k1, rfl⟩ := hk'
      obtain ⟨e1, rfl⟩ := he'
      have hp' := (L.pairForm_spec k1 e1 (cantorPair (emb.toFun (L.stageOf a)) e0)).1 (by
        convert hp using 1; funext i; rcases i with _ | _ | _ | i <;> rfl)
      obtain ⟨rfl, rfl⟩ := pair_inj hp'
      convert ht using 1; funext i; rcases i with _ | _ | _ | i <;> rfl
  exact (pillar3 L.M L.E L.natEmb _ L.baseParams key).2.2 hgap

def omegaE (m b : Nat) : Prop := b = 0 ∧ (cantorUnpair m).1 < (cantorUnpair m).2

theorem pillar5 : ∃ (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (xω : M),
      IsRealWellOrder (realOfElem E natEmb xω) ∧
      Nonempty (StageOrderEmbedding Nat (fun a b => a < b) (realOfElem E natEmb xω)) ∧
      ¬ IsGapOrdinal M E natEmb := by
  have hrel : ∀ i j, relOfReal (realOfElem omegaE id 0) i j ↔ i < j := by
    intro i j
    simp [relOfReal, realOfElem, omegaE, unpair_pair]
  refine ⟨Nat, omegaE, id, 0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro m; rw [hrel]; omega
    · intro a b c; rw [hrel, hrel, hrel]; omega
    · intro a b _ _; rw [hrel, hrel]; omega
    · have : relOfReal (realOfElem omegaE id 0) = (· < ·) := by
        funext i j; exact propext (hrel i j)
      rw [this]; exact wellFounded_lt
  · exact ⟨⟨id, fun s => ⟨s + 1, Or.inl ((hrel _ _).2 (by simp))⟩,
      fun s1 s2 h => (hrel _ _).2 h⟩⟩
  · intro hgap
    obtain ⟨a, ha⟩ := hgap (fun _ => True) ⟨.eq 0 0, id, fun n => by simp [Sat]⟩
    have h0 := (ha 0).1 trivial
    simp [realOfElem, omegaE, cantorUnpair] at h0

end OMA.S_mo_421544

theorem OMA.solution : type_of% @OMA.S_mo_421544.main :=
  ⟨⟨OMA.S_mo_421544.unpair_pair, OMA.S_mo_421544.pair_unpair⟩, fun M E φ σ ρ => OMA.S_mo_421544.subst_lemma M E φ σ ρ,
    OMA.S_mo_421544.pillar3, OMA.S_mo_421544.pillar4, OMA.S_mo_421544.pillar5⟩
