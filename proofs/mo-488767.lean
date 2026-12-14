import OMAStatements.S_mo_488767
import Mathlib
open OMA.S_mo_488767
private theorem u {G} [Group G] (D : Filtration G) (i) : Function.Surjective (tau D i) := by
  rintro ⟨_,x,h,rfl⟩
  exact ⟨⟨x,h⟩,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_488767.main := by
  classical
  intro G _ D k l z o
  let n := k+l-1
  let C (x : D.F k) (y : D.F l) := tau D n ⟨x.val*y.val*x.val⁻¹*y.val⁻¹,D.estimate k l z o _ x.2 _ y.2⟩
  have m (x a : D.F k) (y b : D.F l) (t : tau D k x = tau D k a) (u : tau D l y = tau D l b) : C x y = C a b := by
    let q := QuotientGroup.mk' (D.F (n+1))
    have X : x.val⁻¹*a.val ∈ D.F (k+1) := QuotientGroup.eq.mp (congrArg Subtype.val t)
    have Y : y.val⁻¹*b.val ∈ D.F (l+1) := QuotientGroup.eq.mp (congrArg Subtype.val u)
    have g := D.estimate (k+1) l (by omega) o _ X _ y.2
    have j := D.estimate k (l+1) (by omega) (by omega) _ a.2 _ Y
    have p : k+1+l-1=n+1 := by dsimp [n]; omega
    have w : k+(l+1)-1=n+1 := by dsimp [n]; omega
    rw [p] at g
    rw [w] at j
    have e : q _ = 1 := (QuotientGroup.eq_one_iff _).2 g
    have f : q _ = 1 := (QuotientGroup.eq_one_iff _).2 j
    simp only [map_mul,map_inv] at e f
    apply Subtype.ext
    show q (x.val*y.val*x.val⁻¹*y.val⁻¹) = q (a.val*b.val*a.val⁻¹*b.val⁻¹)
    simp only [map_mul,map_inv]
    have d := congrArg (q x.val * · * q y.val * (q x.val)⁻¹ * (q y.val)⁻¹) e
    have v := congrArg (q a.val*q y.val*(q a.val)⁻¹* · *(q y.val)⁻¹) f
    group at d v ⊢
    exact d.symm.trans v.symm
  let s := fun i => (u D i).hasRightInverse.choose
  have r (i) : Function.RightInverse (s i) (tau D i) := (u D i).hasRightInverse.choose_spec
  refine ⟨fun v w => C (s k v) (s l w), ?_, ?_⟩
  · intro x y
    exact m _ _ _ _ (r _ _) (r _ _)
  · intro B h
    funext v w
    simpa only [r k v, r l w] using h (s k v) (s l w)
