import OMAStatements.S_mo_250903

open OMA.S_mo_250903

namespace OMA.P_mo_250903

def q0 (S : ShiftedTSTModel) : ∀ n, S.T 0 ≃ S.T n
  | 0 => Equiv.refl _
  | n+1 => (q0 S n).trans (S.shift n)

def q1 (S : ShiftedTSTModel) (x y : S.T 0) : Prop :=
  S.mem 0 x (S.shift 0 y)

lemma q2 (S : ShiftedTSTModel) (n : Nat) (x y : S.T 0) :
    S.mem n (q0 S n x) (q0 S (n+1) y) ↔ q1 S x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (S.shift_mem n _ _).symm.trans ih

lemma q3 {M : Type} {T : Nat → Type} (e : ∀ n, M ≃ T n)
    {n m : Nat} (h : n = m) (x : M) :
    (h ▸ e n x : T m) = e m x := by
  cases h
  rfl

lemma q4 {M : Type} {T : Nat → Type}
    (mem : M → M → Prop) (tm : ∀ n, T n → T (n+1) → Prop)
    (e : ∀ n, M ≃ T n)
    (hm : ∀ n x y, tm n (e n x) (e (n+1) y) ↔ mem x y)
    (φ : SetForm) (σ : Nat → Nat) (h : IsStratified σ φ) (ρ : Nat → M) :
    evalTST T tm φ σ h (fun k => e (σ k) (ρ k)) ↔ evalSetForm M mem φ ρ := by
  induction φ generalizing σ ρ with
  | eq i j =>
    change σ i = σ j at h
    change ((h ▸ e (σ i) (ρ i) : T (σ j)) = e (σ j) (ρ j)) ↔ ρ i = ρ j
    rw [q3]
    exact (e (σ j)).injective.eq_iff
  | mem i j =>
    change σ i + 1 = σ j at h
    change tm (σ i) (e (σ i) (ρ i)) (h ▸ e (σ j) (ρ j)) ↔ mem (ρ i) (ρ j)
    rw [q3]
    exact hm _ _ _
  | bot => rfl
  | imp p q hp hq =>
    exact imp_congr (hp σ h.1 ρ) (hq σ h.2 ρ)
  | all p ih =>
    constructor
    · intro H x
      obtain ⟨t, ht⟩ := h
      have he : pushTypedEnv T t σ (fun k => e (σ k) (ρ k)) (e t x) =
          fun k => e (pushLevel t σ k) (pushEnv x ρ k) := by
        funext k
        cases k <;> rfl
      exact (ih _ ht _).mp (he ▸ H t ht (e t x))
    · intro H t ht x
      have he : pushTypedEnv T t σ (fun k => e (σ k) (ρ k)) x =
          fun k => e (pushLevel t σ k) (pushEnv ((e t).symm x) ρ k) := by
        funext k
        cases k with
        | zero => exact ((e t).apply_symm_apply x).symm
        | succ k => rfl
      rw [he]
      exact (ih _ ht _).mpr (H ((e t).symm x))

lemma q5 (S : ShiftedTSTModel) (φ : SetForm) (σ : Nat → Nat)
    (ρ : Nat → S.T 0) (h : IsStratified σ φ) :
    ∃ A : S.T 0, ∀ x : S.T 0, q1 S x A ↔
        evalSetForm (S.T 0) (q1 S) φ (pushEnv x ρ) := by
  obtain ⟨B, hB⟩ := S.comp φ σ h (fun k => q0 S (σ k) (pushEnv (ρ 0) ρ k))
  refine ⟨(q0 S (σ 0 + 1)).symm B, fun x => ?_⟩
  rw [← q2 S (σ 0), Equiv.apply_symm_apply, hB]
  have he : replaceEnv0 S.T σ (fun k => q0 S (σ k) (pushEnv (ρ 0) ρ k))
      (q0 S (σ 0) x) = fun k => q0 S (σ k) (pushEnv x ρ k) := by
    funext k
    cases k <;> rfl
  rw [he]
  exact q4 _ _ (q0 S) (q2 S) _ _ _ _

def q6 (S : ShiftedTSTModel) : NFModel where
  M := S.T 0
  mem := q1 S
  ext x y h := (S.shift 0).injective (S.ext 0 _ _ h)
  stratComp := q5 S

def q7 (N : NFModel) : ShiftedTSTModel where
  T := fun _ => N.M
  mem := fun _ => N.mem
  ext := fun _ => N.ext
  comp φ σ h ρ := by
    obtain ⟨A, hA⟩ := N.stratComp φ σ (fun k => ρ (k+1)) h
    refine ⟨A, fun z => (hA z).trans ?_⟩
    have he : replaceEnv0 (fun _ => N.M) σ ρ z = pushEnv z (fun k => ρ (k+1)) := by
      funext k
      cases k <;> rfl
    rw [he]
    exact (q4 N.mem (fun _ => N.mem) (fun _ => Equiv.refl N.M)
      (fun _ _ _ => Iff.rfl) φ σ h (pushEnv z (fun k => ρ (k+1)))).symm
  shift := fun _ => Equiv.refl _
  shift_mem := fun _ _ _ => Iff.rfl

lemma q8 (X : Type) (n : Nat) (f : powersetType X n → powersetType X (n+1)) :
    ¬ Function.Surjective f := by
  intro H
  obtain ⟨a, ha⟩ := H (fun x => ¬ powersetMem X n x (f x))
  have hh := congrFun ha a
  change powersetMem X n a (f a) = (¬ powersetMem X n a (f a)) at hh
  have hn : ¬ powersetMem X n a (f a) := fun hp => (Iff.of_eq hh).mp hp hp
  exact hn ((Iff.of_eq hh).mpr hn)

lemma q9 (X : Type) (n : Nat) :
    IsEmpty (powersetType X n ≃ powersetType X (n+1)) :=
  ⟨fun e => q8 X n e e.surjective⟩

end OMA.P_mo_250903

open OMA.P_mo_250903

theorem OMA.solution : type_of% @OMA.S_mo_250903.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨q6 S, rfl, fun _ _ => Iff.rfl, q5 S⟩
  · intro N
    exact ⟨q7 N, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
  · intro X
    refine ⟨?_, ?_, q8 X, q9 X⟩
    · intro n x y h
      exact funext (fun z => propext (h z))
    · intro φ σ h ρ
      exact ⟨fun z => evalTST (powersetType X) (powersetMem X) φ σ h
        (replaceEnv0 (powersetType X) σ ρ z), fun _ => Iff.rfl⟩
  · refine ⟨?_, rfl, rfl, ?_, q9 Bool 0⟩
    · rintro ⟨σ, h, -⟩
      exact Nat.succ_ne_self _ h
    · refine ⟨fun _ => False, fun _ => True, ?_, fun _ => id, fun _ => trivial⟩
      intro h
      exact (Eq.mp (congrFun h true).symm trivial)
