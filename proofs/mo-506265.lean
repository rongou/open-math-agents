import OMAStatements.S_mo_506265

/-!
Completing the cube gives a small integral Mordell model. A Heegner point
computed on that model supplies the integer triple below. The kernel checks
its equation and its infinite order. In the coordinate system
(X/D²,Y/D³), doubling preserves the odd numerator X and multiplies D by
2Y. A later iterate returning to the same affine point would then identify
an odd integer with an even one.
-/

namespace LargeMordell

open OMA.S_mo_506265 WeierstrassCurve.Affine

private def coordinates : model.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x,y)

private structure Triple where
  X : ℤ
  Y : ℤ
  D : ℤ

private def rx (s : Triple) : ℚ := s.X / (s.D : ℚ)^2
private def ry (s : Triple) : ℚ := s.Y / (s.D : ℚ)^3
private def tracks (P : model.Point) (s : Triple) := coordinates P = some (rx s, ry s)
private def valid (s : Triple) : Prop := (s.X : ZMod 2) = 1 ∧ s.Y ≠ 0 ∧ s.D ≠ 0

private def nextX (s : Triple) := 9*s.X^4 - 8*s.X*s.Y^2
private def nextY (s : Triple) := 3*s.X^2*(4*s.X*s.Y^2-nextX s) - 8*s.Y^4
private def next (s : Triple) : Triple := ⟨nextX s, nextY s, 2*s.Y*s.D⟩

private theorem still_valid (s : Triple) (h : valid s) : valid (next s) := by
  obtain ⟨hx,hy,hd⟩ := h
  have ux : ((nextX s : ℤ) : ZMod 2) = 1 := by
    simp only [nextX, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx]
    rw [show (9:ZMod 2)=1 by decide, show (8:ZMod 2)=0 by decide]
    simp
  have uy : ((nextY s : ℤ) : ZMod 2) = 1 := by
    simp only [nextY, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx, ux]
    rw [show (3:ZMod 2)=1 by decide, show (4:ZMod 2)=0 by decide,
      show (8:ZMod 2)=0 by decide]
    simp
  refine ⟨ux, ?_, mul_ne_zero (mul_ne_zero (by decide) hy) hd⟩
  change nextY s ≠ 0
  intro hz
  rw [hz] at uy
  norm_num at uy

private theorem follows_double (P : model.Point) (s : Triple) (h : valid s)
    (track : tracks P s) : tracks (2 • P) (next s) := by
  obtain ⟨_,hy,hd⟩ := h
  have hyq : (s.Y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hdq : (s.D : ℚ) ≠ 0 := by exact_mod_cast hd
  cases P with
  | zero => simp [tracks, coordinates] at track
  | some x y ns =>
    simp only [tracks, coordinates, Option.some.injEq, Prod.mk.injEq] at track
    obtain ⟨rfl,rfl⟩ := track
    have yn : ry s ≠ 0 := div_ne_zero hyq (pow_ne_zero _ hdq)
    have diff : ry s ≠ model.negY (rx s) (ry s) := by
      simp only [negY, model, zero_mul, sub_zero]
      intro he
      exact yn (by linarith)
    rw [two_nsmul, Point.add_self_of_Y_ne diff]
    simp only [tracks, coordinates, Option.some.injEq, Prod.mk.injEq]
    rw [slope_of_Y_ne rfl diff]
    constructor <;>
      simp [rx, ry, next, nextX, nextY, addX, addY, negY, negAddY, model] <;>
      field_simp [hyq, hdq] <;> ring

private def orbit : ℕ → model.Point → model.Point
  | 0, P => P
  | n+1, P => 2 • orbit n P

private theorem orbit_smul (n : ℕ) (P : model.Point) : orbit n P = (2^n : ℕ) • P := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [orbit, ih, pow_succ, mul_nsmul]

private theorem orbit_add (n m : ℕ) (P : model.Point) :
    orbit n (orbit m P) = orbit (n+m) P := by
  rw [orbit_smul, orbit_smul, orbit_smul, pow_add, mul_comm (2^n) (2^m), mul_nsmul]

private theorem lift_orbit (n : ℕ) (P : model.Point) (s : Triple)
    (h : valid s) (hs : tracks P s) :
    ∃ (t : Triple) (d : ℤ), valid t ∧ tracks (orbit n P) t ∧
      t.D = d*s.D ∧ (0 < n → Even d) := by
  induction n with
  | zero => exact ⟨s, 1, h, hs, (one_mul _).symm, by omega⟩
  | succ n ih =>
    obtain ⟨t,d,ht,hts,eq,_⟩ := ih
    refine ⟨next t, 2*t.Y*d, still_valid t ht, follows_double _ t ht hts, ?_, ?_⟩
    · change 2*t.Y*t.D = 2*t.Y*d*s.D
      rw [eq]
      ring
    · intro _
      exact ⟨t.Y*d, by ring⟩

private theorem no_return (P : model.Point) (s : Triple) (h : valid s)
    (track : tracks P s) (n : ℕ) (hn : 0 < n) : orbit n P ≠ P := by
  intro eq
  obtain ⟨t,d,ht,ts,td,he⟩ := lift_orbit n P s h track
  rw [eq] at ts
  have same := (Option.some.inj (ts.symm.trans track))
  have equal_x := congrArg Prod.fst same
  change (t.X:ℚ) / (t.D:ℚ)^2 = (s.X:ℚ) / (s.D:ℚ)^2 at equal_x
  have hdq : (s.D:ℚ) ≠ 0 := by exact_mod_cast h.2.2
  have htq : (t.D:ℚ) ≠ 0 := by exact_mod_cast ht.2.2
  have rat : (t.X:ℚ) = (s.X:ℚ)*(d:ℚ)^2 := by
    calc
      _ = ((t.X:ℚ) / (t.D:ℚ)^2) * (t.D:ℚ)^2 := by field_simp
      _ = _ := by rw [equal_x, td]; push_cast; field_simp
  have eqInt : t.X = s.X*d^2 := by exact_mod_cast rat
  have em := congrArg (fun z : ℤ => (z : ZMod 2)) eqInt
  obtain ⟨v,hv⟩ := he hn
  have mod_d : (d : ZMod 2) = 0 := by
    rw [hv, Int.cast_add, ← two_mul, show (2:ZMod 2)=0 by decide, zero_mul]
  simp only [Int.cast_mul, Int.cast_pow, h.1, ht.1, mod_d] at em
  norm_num at em

private theorem infinite_order (P : model.Point) (s : Triple) (h : valid s)
    (hs : tracks P s) : addOrderOf P = 0 := by
  by_contra bad
  have nonrepeat (a b : ℕ) (hab : a < b) : orbit a P ≠ orbit b P := by
    obtain ⟨t,_,ht,tr,_⟩ := lift_orbit a P s h hs
    intro eq
    apply no_return _ t ht tr (b-a) (by omega)
    rw [orbit_add, Nat.sub_add_cancel hab.le]
    exact eq.symm
  let res (n : ℕ) : Fin (addOrderOf P) :=
    ⟨2^n % addOrderOf P, Nat.mod_lt _ (Nat.pos_of_ne_zero bad)⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite res
  have val := congrArg Fin.val eq
  change 2^i % addOrderOf P = 2^j % addOrderOf P at val
  have hit : orbit i P = orbit j P := by
    rw [orbit_smul, orbit_smul, ← mod_addOrderOf_nsmul P (2^i),
      ← mod_addOrderOf_nsmul P (2^j), val]
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · exact nonrepeat i j hlt hit
  · exact nonrepeat j i hlt hit.symm

private theorem transform (x y : ℚ) :
    original x y ↔ model.Equation (toX x) (toY y) := by
  rw [equation_iff]
  simp only [original, model, toX, toY, zero_mul, add_zero]
  constructor
  · intro h
    linear_combination (3249/2:ℚ)^2 * h
  · intro h
    linear_combination (2/3249:ℚ)^2 * h

private theorem invertible :
    Function.Bijective (fun p : ℚ × ℚ => (toX p.1, toY p.2)) := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change toX x = toX u at hx
    change toY y = toY v at hy
    dsimp [toX, toY] at hx hy
    exact Prod.ext (by linarith) (by linarith)
  · rintro ⟨u,v⟩
    refine ⟨⟨((u-1083)/171-2094194294170672539119)/3782234599225650235415, 2*v/3249⟩, ?_⟩
    apply Prod.ext <;> dsimp [toX, toY] <;> ring

private def seed : Triple :=
  ⟨3162458334569358187062331231325853888109777,
   3894228350436067038312065162575538689415800674650195219149913735,
   60979291329565753902⟩

theorem explicit_result : type_of% @OMA.S_mo_506265.main := by
  refine ⟨transform, invertible, ?_⟩
  have good : valid seed := by unfold valid; decide +kernel
  have on_curve : model.Equation (rx seed) (ry seed) := by
    rw [equation_iff]
    norm_num [rx, ry, seed, model]
  have ns : model.Nonsingular (rx seed) (ry seed) := by
    rw [nonsingular_iff']
    refine ⟨on_curve, Or.inr ?_⟩
    norm_num [rx, ry, seed, model]
  obtain ⟨⟨x,y⟩,hp⟩ := invertible.2 (rx seed, ry seed)
  have hx : toX x = rx seed := congrArg Prod.fst hp
  have hy : toY y = ry seed := congrArg Prod.snd hp
  refine ⟨x, y, (transform x y).2 (by rwa [hx,hy]), ?_⟩
  rw [hx,hy]
  exact ⟨ns, infinite_order _ seed good rfl⟩

end LargeMordell

theorem OMA.solution : type_of% @OMA.S_mo_506265.main := LargeMordell.explicit_result
