import OMAStatements.S_mo_376563
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open OMA.S_mo_376563

namespace OMA.P_mo_376563

open Matrix

def T {ι : Type} [Fintype ι] {d : ι → Type} (M : ∀ i, Matrix (d i) (d i) R) [CommRing R] :
    Matrix (∀ i, d i) (∀ i, d i) R := fun a b => ∏ i, M i (a i) (b i)

lemma T_mul {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Type}
    [∀ i, Fintype (d i)] {R : Type} [CommRing R] (M N : ∀ i, Matrix (d i) (d i) R) :
    T (fun i => M i * N i) = T M * T N := by
  ext a b
  simp only [T, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma T_one {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Type}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {R : Type} [CommRing R] :
    T (fun i => (1 : Matrix (d i) (d i) R)) = 1 := by
  ext a b
  simp [T, Matrix.one_apply, Fintype.prod_boole, funext_iff]

section Global
variable {V E R : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [CommRing R]
variable {d : E → ℕ}

abbrev Idx (f : E → V) (v : V) := ∀ e : {e // f e = v}, Fin (d e.1)

def split (d : E → ℕ) (f : E → V) : EdgeIdx d ≃ (∀ v, Idx (d := d) f v) :=
  Equiv.piCongrFiberwise (f := f) (fun _ => Equiv.refl _)

def K (f g : E → V) (M : ∀ v, Matrix (Idx (d := d) f v) (Idx (d := d) g v) R) :
    Matrix (EdgeIdx d) (EdgeIdx d) R := fun a b => ∏ v, M v (split d f a v) (split d g b v)

lemma K_mul (f g h : E → V)
    (M : ∀ v, Matrix (Idx (d := d) f v) (Idx (d := d) g v) R)
    (N : ∀ v, Matrix (Idx (d := d) g v) (Idx (d := d) h v) R) :
    K f h (fun v => M v * N v) = K f g M * K g h N := by
  ext a b
  simp only [K, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (split d g).symm _ _ (fun x => by simp)

lemma K_T (f : E → V) (M : ∀ e, Matrix (Fin (d e)) (Fin (d e)) R) :
    K f f (fun v => T (fun e : {e // f e = v} => M e.1)) = T M := by
  ext a b
  exact Fintype.prod_fiberwise f (fun e => M e (a e) (b e))

lemma trace_eval {G : Type} [Group G] {Γ : OrientedGraph V E} (sn : SpinNetwork Γ G R d)
    (A : Connection E G) :
    spinNetworkEval sn A = Matrix.trace (intertwinerMatrix sn * transportMatrix sn A) := by
  simp only [spinNetworkEval, Matrix.trace, Matrix.diag, Matrix.mul_apply, transportMatrix,
    intertwinerMatrix]
  simp_rw [mul_comm]

lemma global_comm {G : Type} [Group G] {Γ : OrientedGraph V E}
    (sn : SpinNetwork Γ G R d) (g : GaugeTrans V G) :
    T (fun e => sn.rep e (g (Γ.src e))) * intertwinerMatrix sn =
      intertwinerMatrix sn * T (fun e => sn.rep e (g (Γ.tgt e))) := by
  change T _ * K Γ.src Γ.tgt sn.intertwiner = K Γ.src Γ.tgt sn.intertwiner * T _
  rw [← K_T Γ.src, ← K_T Γ.tgt, ← K_mul, ← K_mul]
  congr 1
  funext v
  ext a b
  have ho : ∀ e : OutEdge Γ v, g (Γ.src e.1) = g v := fun e => congrArg g e.2
  have hi : ∀ e : InEdge Γ v, g (Γ.tgt e.1) = g v := fun e => congrArg g e.2
  simpa only [T, Matrix.mul_apply, ho, hi] using sn.intertwines v (g v) a b

lemma invariant {G : Type} [Group G] {Γ : OrientedGraph V E}
    (sn : SpinNetwork Γ G R d) (g : GaugeTrans V G) (A : Connection E G) :
    spinNetworkEval sn (gaugeAct Γ g A) = spinNetworkEval sn A := by
  rw [trace_eval, trace_eval]
  have ht : transportMatrix sn (gaugeAct Γ g A) =
      T (fun e => sn.rep e (g (Γ.tgt e))) * transportMatrix sn A *
        T (fun e => sn.rep e ((g (Γ.src e))⁻¹)) := by
    change T (fun e => sn.rep e (g (Γ.tgt e) * A e * (g (Γ.src e))⁻¹)) =
      T (fun e => sn.rep e (g (Γ.tgt e))) * T (fun e => sn.rep e (A e)) *
        T (fun e => sn.rep e ((g (Γ.src e))⁻¹))
    simp only [map_mul, T_mul]
  have hi : T (fun e => sn.rep e ((g (Γ.src e))⁻¹)) * T (fun e => sn.rep e (g (Γ.src e))) = 1 := by
    rw [← T_mul]
    simp only [← map_mul, inv_mul_cancel, map_one, T_one]
  rw [ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← global_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hi, Matrix.mul_one]

end Global

def conjRep {G R I : Type} [Group G] [CommRing R] [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix I I R) (P Q : Matrix I I R) (hp : P * Q = 1) (hq : Q * P = 1) :
    G →* Matrix I I R where
  toFun g := P * ρ g * Q
  map_one' := by simp [hp]
  map_mul' g h := by
    simp only [map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, hq, Matrix.one_mul]

lemma conjugate_comm {I J R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (A P Q : Matrix I I R) (B S U : Matrix J J R) (M : Matrix I J R)
    (h : A * M = M * B) (hq : Q * P = 1) (hu : U * S = 1) :
    (P * A * Q) * (P * M * U) = (P * M * U) * (S * B * U) := by
  calc
    _ = P * (A * M) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hq, Matrix.one_mul]
    _ = _ := by
      rw [h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U S, hu, Matrix.one_mul]

section Basis
variable {V E G R : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable [Group G] [CommRing R] {Γ : OrientedGraph V E} {d : E → ℕ}
variable (sn : SpinNetwork Γ G R d)
variable (P Q : ∀ e, Matrix (Fin (d e)) (Fin (d e)) R)
variable (hp : ∀ e, P e * Q e = 1) (hq : ∀ e, Q e * P e = 1)

def changed : SpinNetwork Γ G R d where
  rep e := conjRep (sn.rep e) (P e) (Q e) (hp e) (hq e)
  intertwiner v := T (fun e : OutEdge Γ v => P e.1) * sn.intertwiner v *
    T (fun e : InEdge Γ v => Q e.1)
  intertwines v h a b := by
    have hc : T (fun e : OutEdge Γ v => sn.rep e.1 h) * sn.intertwiner v =
        sn.intertwiner v * T (fun e : InEdge Γ v => sn.rep e.1 h) := by
      ext x y
      exact sn.intertwines v h x y
    have ho : T (fun e : OutEdge Γ v => Q e.1) * T (fun e : OutEdge Γ v => P e.1) = 1 := by
      rw [← T_mul]; simp only [hq, T_one]
    have hi : T (fun e : InEdge Γ v => Q e.1) * T (fun e : InEdge Γ v => P e.1) = 1 := by
      rw [← T_mul]; simp only [hq, T_one]
    change (T (fun e : OutEdge Γ v => P e.1 * sn.rep e.1 h * Q e.1) *
        (T (fun e : OutEdge Γ v => P e.1) * sn.intertwiner v * T (fun e : InEdge Γ v => Q e.1))) a b =
      ((T (fun e : OutEdge Γ v => P e.1) * sn.intertwiner v * T (fun e : InEdge Γ v => Q e.1)) *
        T (fun e : InEdge Γ v => P e.1 * sn.rep e.1 h * Q e.1)) a b
    simp only [T_mul]
    rw [conjugate_comm _ _ _ _ _ _ _ hc ho hi]

lemma changed_spec : IsBasisConjugate sn (changed sn P Q hp hq) P Q := by
  refine ⟨fun e g => rfl, fun v a b => ?_⟩
  simp only [changed, Matrix.mul_apply, T, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma basis_inv (hq : ∀ e, Q e * P e = 1) (sn' : SpinNetwork Γ G R d) (hc : IsBasisConjugate sn sn' P Q)
    (A : Connection E G) : spinNetworkEval sn' A = spinNetworkEval sn A := by
  rw [trace_eval, trace_eval]
  have ht : transportMatrix sn' A = T P * transportMatrix sn A * T Q := by
    change T (fun e => sn'.rep e (A e)) = T P * T (fun e => sn.rep e (A e)) * T Q
    simp only [hc.1, T_mul]
  have hs : intertwinerMatrix sn' = T P * intertwinerMatrix sn * T Q := by
    change K Γ.src Γ.tgt sn'.intertwiner = T P * K Γ.src Γ.tgt sn.intertwiner * T Q
    rw [← K_T Γ.src P, ← K_T Γ.tgt Q, ← K_mul, ← K_mul]
    congr 1
    funext v
    ext a b
    rw [hc.2]
    simp only [Matrix.mul_apply, T, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi : T Q * T P = 1 := by
    rw [← T_mul]; simp only [hq, T_one]
  rw [ht, hs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T Q) (T P), hi, Matrix.one_mul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hi, Matrix.mul_one]

end Basis

end OMA.P_mo_376563

open OMA.P_mo_376563

theorem OMA.solution : type_of% @OMA.S_mo_376563.main := by
  constructor
  · intro V E _ _ _ _ Γ G _ R _ d sn
    refine ⟨invariant sn, ⟨Quot.lift (spinNetworkEval sn) ?_, fun _ => rfl⟩, trace_eval sn, ?_⟩
    · rintro A B ⟨g, rfl⟩
      exact (invariant sn g A).symm
    · intro P Q hp hq
      exact ⟨⟨changed sn P Q hp hq, changed_spec sn P Q hp hq⟩, fun sn' hc A => basis_inv sn P Q hq sn' hc A⟩
  · intro G _ R _ n ρ
    let e₁ : InIdx loopGraph (fun _ => n) () ≃ Fin n :=
      ⟨fun a => a ⟨(), rfl⟩, fun i _ => i, fun a => by funext e; congr, fun _ => rfl⟩
    let e₂ : OutIdx loopGraph (fun _ => n) () ≃ Fin n :=
      ⟨fun a => a ⟨(), rfl⟩, fun i _ => i, fun a => by funext e; congr, fun _ => rfl⟩
    let sn : SpinNetwork loopGraph G R (fun _ => n) := {
      rep := fun _ => ρ
      intertwiner := fun v => match v with | () => fun a b => if e₂ a = e₁ b then 1 else 0
      intertwines := by
        intro v h a b
        cases v
        calc
          _ = ∑ a' : OutIdx loopGraph (fun _ => n) (), ρ h (e₂ a) (e₂ a') *
              (if e₂ a' = e₁ b then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            congr 1
            exact Fintype.prod_subsingleton (fun e : OutEdge loopGraph () => ρ h (a e) (x e)) ⟨(), rfl⟩
          _ = ∑ b' : InIdx loopGraph (fun _ => n) (), (if e₂ a = e₁ b' then 1 else 0) *
              ρ h (e₁ b') (e₁ b) := by
            rw [Fintype.sum_equiv e₂ _ (fun i => ρ h (e₂ a) i * (if i = e₁ b then 1 else 0)) (fun _ => rfl),
              Fintype.sum_equiv e₁ _ (fun i => (if e₂ a = i then 1 else 0) * ρ h i (e₁ b)) (fun _ => rfl)]
            simp
          _ = _ := by
            apply Finset.sum_congr rfl
            intro x _
            congr 1
            exact (Fintype.prod_subsingleton (fun e : InEdge loopGraph () => ρ h (x e) (b e)) ⟨(), rfl⟩).symm
    }
    refine ⟨sn, fun g => rfl, fun a b => rfl, ?_⟩
    intro A
    let e : EdgeIdx (fun _ : Unit => n) ≃ Fin n := Equiv.funUnique Unit (Fin n)
    unfold spinNetworkEval
    simp only [Fintype.prod_unique, sn, restrictOut, restrictIn]
    change (∑ a : EdgeIdx (fun _ : Unit => n), ∑ b : EdgeIdx (fun _ : Unit => n),
      ρ (A ()) (e b) (e a) * (if e a = e b then 1 else 0)) = Matrix.trace (ρ (A ()))
    rw [Fintype.sum_equiv e _ (fun i => ∑ j : Fin n, ρ (A ()) j i * (if i = j then 1 else 0)) (fun a => by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl))]
    simp [Matrix.trace, Matrix.diag]
