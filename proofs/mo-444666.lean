import OMAStatements.S_mo_444666

namespace OMA.P_mo_444666

open OMA.S_mo_444666

private theorem bounds {n : ℕ} (i : Fin n) :
    (0 ≤ (i.val:ℤ) ∧ (i.val:ℤ) < scale n) ∧ (0 ≤ (i.val:ℤ)^2 ∧ (i.val:ℤ)^2 < scale n) := by
  have hi : (i.val:ℤ) < (n:ℤ) := by exact_mod_cast i.isLt
  have hn : 0 ≤ (n:ℤ) := by positivity
  have hsq : (i.val:ℤ)^2 ≤ (n:ℤ)^2 := by gcongr
  dsimp [scale]
  constructor <;> constructor <;> first | positivity | nlinarith [sq_nonneg (n:ℤ), mul_nonneg hn (sq_nonneg (n:ℤ))]

private theorem congrs {n : ℕ} (p : Fin n → Point) (i : Fin n) :
    (draw p i).1 ≡ (i.val:ℤ) [ZMOD scale n] ∧
    (draw p i).2 ≡ (i.val:ℤ)^2 [ZMOD scale n] := by
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨-(p i).1, by simp [draw]⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-(p i).2, by simp [draw]⟩

private theorem triple {n : ℕ} (p : Fin n → Point) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    area (draw p i) (draw p j) (draw p k) ≠ 0 := by
  let a : ℤ := i.val
  let b : ℤ := j.val
  let c : ℤ := k.val
  have h₁ : a < b := Int.ofNat_lt.mpr (show i.val < j.val from hij)
  have h₂ : b < c := Int.ofNat_lt.mpr (show j.val < k.val from hjk)
  have ha : 0 ≤ a := Int.natCast_nonneg _
  have hc : c < (n:ℤ) := Int.ofNat_lt.mpr k.isLt
  let v := (b-a)*(c-a)*(c-b)
  have hv : 0 < v := mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂)
  have hsmall : v < scale n := by
    change (b-a)*(c-a)*(c-b) < ((n:ℤ)+1)^3
    rw [pow_succ, pow_two]
    have hab : 0 ≤ b-a := by omega
    have hac : 0 ≤ c-a := by omega
    have hh := mul_nonneg hab hac
    gcongr <;> omega
  have hi := congrs p i
  have hj := congrs p j
  have hk := congrs p k
  have hm := (((hj.1.sub hi.1).mul (hk.2.sub hi.2)).sub ((hk.1.sub hi.1).mul (hj.2.sub hi.2)))
  change area (draw p i) (draw p j) (draw p k) ≡ (b-a)*(c^2-a^2)-(c-a)*(b^2-a^2) [ZMOD scale n] at hm
  have id : (b-a)*(c^2-a^2)-(c-a)*(b^2-a^2) = v := by dsimp [v]; ring
  rw [id] at hm
  intro h
  rw [h] at hm
  exact (not_le_of_gt hsmall) (Int.le_of_dvd hv (Int.modEq_zero_iff_dvd.mp hm.symm))

private def before (a b c d : ℤ) : Prop := max a b < min c d

set_option maxHeartbeats 2000000 in
private theorem boxes {a b c d : Point} (hab : gridEdge a b) (hcd : gridEdge c d)
    (hsep : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    before a.1 b.1 c.1 d.1 ∨ before c.1 d.1 a.1 b.1 ∨
    before a.2 b.2 c.2 d.2 ∨ before c.2 d.2 a.2 b.2 := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  rcases c with ⟨z,w⟩
  rcases d with ⟨r,s⟩
  simp only [gridEdge, before, ne_eq, Prod.mk.injEq, max_lt_iff, lt_min_iff] at *
  obtain ⟨h1,h2,h3,h4⟩ := hsep
  rcases hab with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;>
    rcases hcd with ⟨g, g' | g'⟩ | ⟨g, g' | g'⟩ <;> subst_vars <;> simp_all <;> omega

private theorem lift_lt {D x y a b : ℤ} (hD : 0 ≤ D) (ha : a < D) (hb : 0 ≤ b) (h : x < y) :
    D*x+a < D*y+b := by
  have hh := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hD
  linarith

private theorem segment_bounds (F : (ℝ × ℝ) →ₗ[ℝ] ℝ) {p q z : ℝ × ℝ}
    (hz : z ∈ segment ℝ p q) : min (F p) (F q) ≤ F z ∧ F z ≤ max (F p) (F q) := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hz
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · calc
      min (F p) (F q) = a * min (F p) (F q) + b * min (F p) (F q) := by rw [← add_mul,hs,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · calc
      _ ≤ a * max (F p) (F q) + b * max (F p) (F q) := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = _ := by rw [← add_mul,hs,one_mul]

private theorem disj_of_before (F : (ℝ × ℝ) →ₗ[ℝ] ℝ) {a b c d : ℝ × ℝ}
    (h : max (F a) (F b) < min (F c) (F d)) : Disjoint (segment ℝ a b) (segment ℝ c d) := by
  refine Set.disjoint_left.mpr (fun z h₁ h₂ => ?_)
  exact (not_le_of_gt h) ((segment_bounds F h₂).1.trans (segment_bounds F h₁).2)

end OMA.P_mo_444666

open OMA.S_mo_444666 OMA.P_mo_444666 in
theorem OMA.solution : type_of% @OMA.S_mo_444666.main := by
  intro n p hp
  have ix {i j : Fin n} (h : (p i).1 < (p j).1) : (draw p i).1 < (draw p j).1 :=
    lift_lt (by dsimp [scale]; positivity) (bounds i).1.2 (bounds j).1.1 h
  have iy {i j : Fin n} (h : (p i).2 < (p j).2) : (draw p i).2 < (draw p j).2 :=
    lift_lt (by dsimp [scale]; positivity) (bounds i).2.2 (bounds j).2.1 h
  refine ⟨?_, fun _ _ _ => triple p, ?_⟩
  · intro i j h
    have hh := (congrs p i).1.symm.trans ((congrArg Prod.fst h) ▸ (congrs p j).1)
    apply Fin.ext
    change (i.val:ℤ) % scale n = (j.val:ℤ) % scale n at hh
    rw [Int.emod_eq_of_lt (bounds i).1.1 (bounds i).1.2, Int.emod_eq_of_lt (bounds j).1.1 (bounds j).1.2] at hh
    exact_mod_cast hh
  · intro o
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    intro e he f hf hsep
    obtain ⟨ei,ej⟩ := e
    obtain ⟨fi,fj⟩ := f
    obtain ⟨ac,ad,bc,bd⟩ := hsep
    have hs := boxes (h.2.2 _ he) (h.2.2 _ hf) ⟨hp.ne ac, hp.ne ad, hp.ne bc, hp.ne bd⟩
    have X {i j k l : Fin n} (hX : before (p i).1 (p j).1 (p k).1 (p l).1) :
        Disjoint (segment ℝ (plane (draw p i)) (plane (draw p j)))
          (segment ℝ (plane (draw p k)) (plane (draw p l))) := by
      apply disj_of_before (LinearMap.fst ℝ ℝ ℝ)
      change max ((draw p i).1:ℝ) ((draw p j).1:ℝ) < min ((draw p k).1:ℝ) ((draw p l).1:ℝ)
      simp only [before, max_lt_iff, lt_min_iff] at hX
      simp only [max_lt_iff, lt_min_iff]
      exact_mod_cast And.intro (And.intro (ix hX.1.1) (ix hX.1.2)) (And.intro (ix hX.2.1) (ix hX.2.2))
    have Y {i j k l : Fin n} (hY : before (p i).2 (p j).2 (p k).2 (p l).2) :
        Disjoint (segment ℝ (plane (draw p i)) (plane (draw p j)))
          (segment ℝ (plane (draw p k)) (plane (draw p l))) := by
      apply disj_of_before (LinearMap.snd ℝ ℝ ℝ)
      change max ((draw p i).2:ℝ) ((draw p j).2:ℝ) < min ((draw p k).2:ℝ) ((draw p l).2:ℝ)
      simp only [before, max_lt_iff, lt_min_iff] at hY
      simp only [max_lt_iff, lt_min_iff]
      exact_mod_cast And.intro (And.intro (iy hY.1.1) (iy hY.1.2)) (And.intro (iy hY.2.1) (iy hY.2.2))
    rcases hs with H|H|H|H
    · exact X H
    · exact (X H).symm
    · exact Y H
    · exact (Y H).symm

