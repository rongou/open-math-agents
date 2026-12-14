import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A descent for the form (15u^2+5v^2+3w^2) by rational isometries, adapted from proofs/OeisA287616.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean. -/

namespace A287616Exterior

open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt
  OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank
  OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd
  OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt
  from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1
private abbrev repRank := OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank

private def Norm (n u v w : ℕ) : Prop :=
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23

private def Prim (u v w : ℕ) : Prop := u.gcd (v.gcd w) = 1

private def Defects (u v w : ℕ) : Prop :=
  v % 6 = 5 ∧ w % 10 = 9 ∧ u % 4 = v % 4 ∧ (u + w) % 3 ≠ 0

private def NoRepair (n : ℕ) : Prop :=
  ∀ u v w, Norm n u v w → Prim u v w → u % 2 = 1 → v % 2 = 1 → w % 2 = 1 →
    Defects u v w

private structure Row where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq

private def Row.eval (r : Row) (u v w : ℤ) : ℤ := r.x * u + r.y * v + r.z * w

private structure Move where
  d : ℕ
  a : Row
  b : Row
  c : Row
deriving DecidableEq

private def Move.valid (m : Move) : Prop :=
  0 < m.d ∧ m.d ∣ 24 ∧
  15*m.a.x^2 + 5*m.b.x^2 + 3*m.c.x^2 = 15*(m.d:ℤ)^2 ∧
  15*m.a.y^2 + 5*m.b.y^2 + 3*m.c.y^2 = 5*(m.d:ℤ)^2 ∧
  15*m.a.z^2 + 5*m.b.z^2 + 3*m.c.z^2 = 3*(m.d:ℤ)^2 ∧
  15*m.a.x*m.a.y + 5*m.b.x*m.b.y + 3*m.c.x*m.c.y = 0 ∧
  15*m.a.x*m.a.z + 5*m.b.x*m.b.z + 3*m.c.x*m.c.z = 0 ∧
  15*m.a.y*m.a.z + 5*m.b.y*m.b.z + 3*m.c.y*m.c.z = 0 ∧
  m.c.x % 5 = 0 ∧ m.c.y % 5 = 0 ∧ (m.c.z - m.d) % 5 = 0

private instance (m : Move) : Decidable m.valid := by
  unfold Move.valid
  infer_instance

private theorem coprime_form (n : ℕ) : Nat.Coprime (15 * 24) (120 * n + 23) := by
  have hc : Nat.Coprime 30 (120*n+23) := by
    change Nat.gcd 30 (120*n+23) = 1
    rw [Nat.gcd_rec, show (120*n+23)%30=23 by omega]
    decide
  exact Nat.Coprime.coprime_dvd_left (by decide : 15*24 ∣ 30^5) (hc.pow_left 5)

private theorem move_norm_prim {m : Move} (hm : m.valid) {n u v w : ℕ}
    (hn : Norm n u v w) (hp : Prim u v w) {a b c : ℤ}
    (ha : (m.d:ℤ)*a = m.a.eval u v w) (hb : (m.d:ℤ)*b = m.b.eval u v w)
    (hc : (m.d:ℤ)*c = m.c.eval u v w) :
    Norm n a.natAbs b.natAbs c.natAbs ∧ Prim a.natAbs b.natAbs c.natAbs := by
  obtain ⟨hd, hdvd, xx, yy, zz, xy, xz, yz, _, _, _⟩ := hm
  have hd0 : (m.d:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hn' : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by
    exact_mod_cast hn
  unfold Row.eval at ha hb hc
  have he : (m.d:ℤ)^2*(15*a^2+5*b^2+3*c^2-(120*(n:ℤ)+23)) = 0 := by
    linear_combination
      15*((m.d:ℤ)*a+(m.a.x*u+m.a.y*v+m.a.z*w))*ha +
      5*((m.d:ℤ)*b+(m.b.x*u+m.b.y*v+m.b.z*w))*hb +
      3*((m.d:ℤ)*c+(m.c.x*u+m.c.y*v+m.c.z*w))*hc +
      (u:ℤ)^2*xx + (v:ℤ)^2*yy + (w:ℤ)^2*zz +
      (2*(u:ℤ)*v)*xy + (2*(u:ℤ)*w)*xz + (2*(v:ℤ)*w)*yz + (m.d:ℤ)^2*hn'
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd0)
  have q : Norm n a.natAbs b.natAbs c.natAbs := by
    unfold Norm
    suffices 15*(a.natAbs:ℤ)^2+5*(b.natAbs:ℤ)^2+3*(c.natAbs:ℤ)^2=120*(n:ℤ)+23 by
      exact_mod_cast this
    simpa only [Int.natCast_natAbs, sq_abs] using sub_eq_zero.mp he'
  refine ⟨q, ?_⟩
  let g := a.natAbs.gcd (b.natAbs.gcd c.natAbs)
  have ga : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have gb : g ∣ b.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gc : g ∣ c.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have da := Int.ofNat_dvd_left.mpr ga
  have db := Int.ofNat_dvd_left.mpr gb
  have dc := Int.ofNat_dvd_left.mpr gc
  have inv₁ : 15*(m.d:ℤ)*u = 15*m.a.x*a + 5*m.b.x*b + 3*m.c.x*c := by
    apply mul_left_cancel₀ hd0
    linear_combination -15*m.a.x*ha - 5*m.b.x*hb - 3*m.c.x*hc -
      (u:ℤ)*xx - (v:ℤ)*xy - (w:ℤ)*xz
  have inv₂ : 15*(m.d:ℤ)*v = 45*m.a.y*a + 15*m.b.y*b + 9*m.c.y*c := by
    apply mul_left_cancel₀ hd0
    linear_combination -45*m.a.y*ha - 15*m.b.y*hb - 9*m.c.y*hc -
      3*(u:ℤ)*xy - 3*(v:ℤ)*yy - 3*(w:ℤ)*yz
  have inv₃ : 15*(m.d:ℤ)*w = 75*m.a.z*a + 25*m.b.z*b + 15*m.c.z*c := by
    apply mul_left_cancel₀ hd0
    linear_combination -75*m.a.z*ha - 25*m.b.z*hb - 15*m.c.z*hc -
      5*(u:ℤ)*xz - 5*(v:ℤ)*yz - 5*(w:ℤ)*zz
  have du : g ∣ 15*m.d*u := by
    exact_mod_cast (inv₁ ▸ dvd_add (dvd_add (da.mul_left _) (db.mul_left _)) (dc.mul_left _))
  have dv : g ∣ 15*m.d*v := by
    exact_mod_cast (inv₂ ▸ dvd_add (dvd_add (da.mul_left _) (db.mul_left _)) (dc.mul_left _))
  have dw : g ∣ 15*m.d*w := by
    exact_mod_cast (inv₃ ▸ dvd_add (dvd_add (da.mul_left _) (db.mul_left _)) (dc.mul_left _))
  have gd : g ∣ (15*m.d*u).gcd ((15*m.d*v).gcd (15*m.d*w)) :=
    Nat.dvd_gcd du (Nat.dvd_gcd dv dw)
  unfold Prim at hp
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hp, mul_one] at gd
  have gq : g ∣ 120*n+23 := by
    rw [← q]
    exact dvd_add (dvd_add ((ga.pow (by decide : 2 ≠ 0)).mul_left 15)
      ((gb.pow (by decide : 2 ≠ 0)).mul_left 5)) ((gc.pow (by decide : 2 ≠ 0)).mul_left 3)
  have hh := Nat.dvd_gcd (gd.trans (Nat.mul_dvd_mul_left 15 hdvd)) gq
  rw [(coprime_form n).gcd_eq_one] at hh
  exact Nat.dvd_one.mp hh

private theorem denominator_mod_five {m : Move} (hm : m.valid) : (m.d:ℤ).gcd 5 = 1 := by
  exact (Nat.Coprime.coprime_dvd_left hm.2.1 (by decide : Nat.Coprime 24 5)).gcd_eq_one

private theorem move_w_residue {m : Move} (hm : m.valid) {u v w c : ℤ}
    (hc : (m.d:ℤ)*c = m.c.eval u v w) : c % 5 = w % 5 := by
  have hcop := denominator_mod_five hm
  obtain ⟨_, _, _, _, _, _, _, _, hx, hy, hz⟩ := hm
  have h : (m.d:ℤ)*c ≡ (m.d:ℤ)*w [ZMOD 5] := by
    rw [hc]
    unfold Row.eval
    have e₁ : m.c.x ≡ 0 [ZMOD 5] := hx
    have e₂ : m.c.y ≡ 0 [ZMOD 5] := hy
    have e₃ : m.c.z ≡ (m.d:ℤ) [ZMOD 5] := by
      apply Int.modEq_iff_dvd.mpr
      exact dvd_neg.mp (by simpa using Int.dvd_of_emod_eq_zero hz)
    simpa using ((e₁.mul (Int.ModEq.refl u)).add (e₂.mul (Int.ModEq.refl v))).add
      (e₃.mul (Int.ModEq.refl w))
  change c ≡ w [ZMOD 5]
  simpa [Int.gcd_comm 5, hcop] using h.cancel_left_div_gcd (by decide : (0:ℤ) < 5)

private theorem noRepair_signs {n : ℕ} (h : NoRepair n) {a b c : ℤ}
    (hq : Norm n a.natAbs b.natAbs c.natAbs) (hp : Prim a.natAbs b.natAbs c.natAbs)
    (ao : a % 2 = 1) (bo : b % 2 = 1) (co : c % 2 = 1)
    (b3 : b % 3 = 2) (c5 : c % 5 = 4) (ab4 : a % 4 = b % 4) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (a + c) % 3 ≠ 0 := by
  obtain ⟨db, dc, dab, dac⟩ := h _ _ _ hq hp
    (ElementaryChambers.natAbs_odd ao) (ElementaryChambers.natAbs_odd bo)
    (ElementaryChambers.natAbs_odd co)
  have bp : 0 ≤ b := by
    by_contra! hneg
    have he := Int.ofNat_natAbs_of_nonpos hneg.le
    omega
  have cp : 0 ≤ c := by
    by_contra! hneg
    have he := Int.ofNat_natAbs_of_nonpos hneg.le
    omega
  have eb := Int.natAbs_of_nonneg bp
  have ec := Int.natAbs_of_nonneg cp
  have ap : 0 ≤ a := by
    by_contra! hneg
    have he := Int.ofNat_natAbs_of_nonpos hneg.le
    omega
  have ea := Int.natAbs_of_nonneg ap
  exact ⟨ap, bp, cp, by omega⟩

private theorem v_coprime {v : ℕ} (h : v % 6 = 5) : Nat.Coprime v 288 := by
  have hc : Nat.Coprime v 6 := by
    change v.gcd 6 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, h]
    decide
  exact Nat.Coprime.coprime_dvd_right (by decide : 288 ∣ 6^5) (hc.pow_right 5)

private theorem v_cancel {v k : ℕ} (hv : v % 6 = 5) (hk : k ∣ 288) (hk0 : 0 < k)
    {x y : ℤ} (h : (v:ℤ)*x ≡ (v:ℤ)*y [ZMOD (k:ℤ)]) : x ≡ y [ZMOD (k:ℤ)] := by
  have he : (k:ℤ).gcd (v:ℤ) = 1 :=
    (Nat.Coprime.coprime_dvd_left hk (v_coprime hv).symm).gcd_eq_one
  simpa only [he, Nat.cast_one, Int.ediv_one] using
    h.cancel_left_div_gcd (by exact_mod_cast hk0)

private def resU (i : Fin 72) : ℤ := 4 * (i.val:ℤ) + 1
private def resW (j : Fin 144) : ℤ := 2 * (j.val:ℤ) + 1

private theorem normalize {u v w : ℕ} (hv : v % 6 = 5) (h4 : u % 4 = v % 4)
    (hw : w % 2 = 1) :
    ∃ (i : Fin 72) (j : Fin 144), (u:ℤ) ≡ (v:ℤ)*resU i [ZMOD 288] ∧
      (w:ℤ) ≡ (v:ℤ)*resW j [ZMOD 288] := by
  obtain ⟨t, ht⟩ := Int.mod_coprime (v_coprime hv)
  let a := ((u:ℤ)*t) % 288
  let c := ((w:ℤ)*t) % 288
  have mul_inv (x : ℤ) : x ≡ (v:ℤ)*((x*t) % 288) [ZMOD 288] := by
    have e₁ := (Int.ModEq.refl x).mul ht
    have e₂ := (Int.ModEq.refl (n := (288:ℤ)) (v:ℤ)).mul (Int.mod_modEq (x*t) 288)
    rw [mul_one, mul_left_comm] at e₁
    exact e₁.symm.trans e₂.symm
  have ha := mul_inv u
  have hc := mul_inv w
  change (u:ℤ) ≡ (v:ℤ)*a [ZMOD 288] at ha
  change (w:ℤ) ≡ (v:ℤ)*c [ZMOD 288] at hc
  have ha4 : a % 4 = 1 := by
    have h₁ : (u:ℤ) ≡ (v:ℤ) [ZMOD 4] := by
      exact_mod_cast h4
    have h₂ := ha.of_dvd (by decide : (4:ℤ) ∣ 288)
    have h₃ : (v:ℤ)*a ≡ (v:ℤ)*1 [ZMOD 4] := by simpa using h₂.symm.trans h₁
    exact v_cancel hv (by decide : 4 ∣ 288) (by decide) h₃
  have hc2 : c % 2 = 1 := by
    have h₁ : (w:ℤ) ≡ (v:ℤ) [ZMOD 2] := by
      change (w:ℤ)%2 = (v:ℤ)%2
      omega
    have h₂ := hc.of_dvd (by decide : (2:ℤ) ∣ 288)
    have h₃ : (v:ℤ)*c ≡ (v:ℤ)*1 [ZMOD 2] := by simpa using h₂.symm.trans h₁
    exact v_cancel hv (by decide : 2 ∣ 288) (by decide) h₃
  have hab : 0 ≤ a ∧ a < 288 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hcb : 0 ≤ c ∧ c < 288 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  let i : Fin 72 := ⟨(a/4).toNat, by omega⟩
  let j : Fin 144 := ⟨(c/2).toNat, by omega⟩
  have e₁ : resU i = a := by dsimp [resU, i]; omega
  have e₂ : resW j = c := by dsimp [resW, j]; omega
  exact ⟨i, j, e₁.symm ▸ ha, e₂.symm ▸ hc⟩

private def Move.fits (m : Move) (r s : ℤ) : Prop :=
  let d : ℤ := m.d
  let a := m.a.eval r 1 s
  let b := m.b.eval r 1 s
  let c := m.c.eval r 1 s
  a % d = 0 ∧ b % d = 0 ∧ c % d = 0 ∧
  (a/d) % 2 = 1 ∧ (b/d) % 2 = 1 ∧ (c/d) % 2 = 1 ∧
  (b/d) % 3 = 1 ∧ (a/d) % 4 = (b/d) % 4

private instance (m : Move) (r s : ℤ) : Decidable (m.fits r s) := by
  unfold Move.fits
  infer_instance

private def Move.ready (m : Move) (r s : ℤ) : Prop :=
  (m.a.eval r 1 s / (m.d:ℤ) + m.c.eval r 1 s / (m.d:ℤ)) % 3 = 0

private instance (m : Move) (r s : ℤ) : Decidable (m.ready r s) := by
  unfold Move.ready
  infer_instance

private theorem eval_mod (row : Row) {u v w r s M : ℤ}
    (hu : u ≡ v*r [ZMOD M]) (hw : w ≡ v*s [ZMOD M]) :
    row.eval u v w ≡ v * row.eval r 1 s [ZMOD M] := by
  unfold Row.eval
  have h := (((Int.ModEq.refl row.x).mul hu).add (Int.ModEq.refl (row.y*v))).add
    ((Int.ModEq.refl row.z).mul hw)
  convert h using 1
  ring

private theorem eval_div {d : ℕ} (hd0 : 0 < d) {M a b v : ℤ}
    (h₁ : (d:ℤ)*12 ∣ M) (hb : (d:ℤ) ∣ b) (ha : a ≡ v*b [ZMOD M]) :
    ∃ x : ℤ, (d:ℤ)*x = a ∧ x ≡ v*(b/(d:ℤ)) [ZMOD 12] := by
  have hd0' : (d:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
  have he := Int.ediv_mul_cancel hb
  have h₂ := ha.of_dvd h₁
  have h₃ : (d:ℤ) ∣ a := by
    have hdiff := (dvd_mul_right (d:ℤ) 12).trans (Int.modEq_iff_dvd.mp h₂)
    simpa using dvd_sub (hb.mul_left v) hdiff
  refine ⟨a/d, ?_, ?_⟩
  · rw [mul_comm, Int.ediv_mul_cancel h₃]
  · apply Int.ModEq.mul_left_cancel' hd0'
    convert h₂ using 1
    · rw [mul_comm, Int.ediv_mul_cancel h₃]
    · calc
        (d:ℤ)*(v*(b/(d:ℤ))) = v*((b/(d:ℤ))*(d:ℤ)) := by ring
        _ = v*b := by rw [he]

private theorem forced_move {m : Move} {n u v w : ℕ} {r s : ℤ}
    (no : NoRepair n) (hn : Norm n u v w) (hp : Prim u v w)
    (hv : v % 6 = 5) (hw : w % 10 = 9)
    (hu' : (u:ℤ) ≡ (v:ℤ)*r [ZMOD 288]) (hw' : (w:ℤ) ≡ (v:ℤ)*s [ZMOD 288])
    (hm : m.valid) (hf : m.fits r s) :
    (0 ≤ m.a.eval u v w ∧ 0 ≤ m.b.eval u v w ∧ 0 ≤ m.c.eval u v w) ∧ ¬m.ready r s := by
  obtain ⟨dfa, dfb, dfc, ao, bo, co, b₃, ab₄⟩ := hf
  let ar := m.a.eval r 1 s / (m.d:ℤ)
  let br := m.b.eval r 1 s / (m.d:ℤ)
  let cr := m.c.eval r 1 s / (m.d:ℤ)
  have hdvd : (m.d:ℤ)*12 ∣ 288 := by
    have e := Nat.mul_dvd_mul_left 12 hm.2.1
    have e₁ : 12*(m.d:ℤ) ∣ 288 := by exact_mod_cast e
    simpa only [mul_comm] using e₁
  obtain ⟨a, ha, mae⟩ := eval_div hm.1 hdvd (Int.dvd_of_emod_eq_zero dfa) (eval_mod m.a hu' hw')
  obtain ⟨b, hb, mbe⟩ := eval_div hm.1 hdvd (Int.dvd_of_emod_eq_zero dfb) (eval_mod m.b hu' hw')
  obtain ⟨c, hc, mce⟩ := eval_div hm.1 hdvd (Int.dvd_of_emod_eq_zero dfc) (eval_mod m.c hu' hw')
  change a ≡ (v:ℤ)*ar [ZMOD 12] at mae
  change b ≡ (v:ℤ)*br [ZMOD 12] at mbe
  change c ≡ (v:ℤ)*cr [ZMOD 12] at mce
  have v₂ : (v:ℤ) ≡ 1 [ZMOD 2] := by change (v:ℤ)%2 = 1; omega
  have odd_of {x t : ℤ} (h : x ≡ (v:ℤ)*t [ZMOD 12]) (ht : t % 2 = 1) : x % 2 = 1 := by
    have e : t ≡ 1 [ZMOD 2] := ht
    change x ≡ 1 [ZMOD 2]
    simpa only [one_mul] using (h.of_dvd (by decide : (2:ℤ) ∣ 12)).trans (v₂.mul e)
  have v₃ : (v:ℤ) ≡ 2 [ZMOD 3] := by change (v:ℤ)%3 = 2; omega
  have bmod : b % 3 = 2 := by
    have hbr : br ≡ 1 [ZMOD 3] := b₃
    change b ≡ 2 [ZMOD 3]
    simpa only [mul_one] using (mbe.of_dvd (by decide : (3:ℤ) ∣ 12)).trans (v₃.mul hbr)
  have amod : a % 4 = b % 4 := by
    have hr : ar ≡ br [ZMOD 4] := ab₄
    have hd : (4:ℤ) ∣ 12 := by decide
    exact (mae.of_dvd hd).trans (((Int.ModEq.refl (v:ℤ)).mul hr).trans (mbe.of_dvd hd).symm)
  have cmod := move_w_residue hm hc
  have ⟨hq, hprim⟩ := move_norm_prim hm hn hp ha hb hc
  have ⟨ap, bp, cp, nz⟩ := noRepair_signs no hq hprim
    (odd_of mae ao) (odd_of mbe bo) (odd_of mce co) bmod (by omega) amod
  have hd : (0:ℤ) ≤ m.d := by positivity
  refine ⟨⟨ha ▸ mul_nonneg hd ap, hb ▸ mul_nonneg hd bp, hc ▸ mul_nonneg hd cp⟩, ?_⟩
  intro ready
  have hd₃ : (3:ℤ) ∣ 12 := by decide
  have hsum : a+c ≡ (v:ℤ)*(ar+cr) [ZMOD 3] := by
    rw [mul_add]
    exact (mae.of_dvd hd₃).add (mce.of_dvd hd₃)
  have hr : ar+cr ≡ 0 [ZMOD 3] := ready
  change ¬a+c ≡ 0 [ZMOD 3] at nz
  exact nz (by simpa only [mul_zero] using hsum.trans ((Int.ModEq.refl (v:ℤ)).mul hr))

private def Axis (k u v w : ℕ) : Prop :=
  (u:ℤ) ≡ (v:ℤ) [ZMOD 288] ∧ (w:ℤ) ≡ (k:ℤ)*v [ZMOD 144]

private theorem normalization_guard {u v w : ℕ} {r s : ℤ}
    (hnz : (u + w) % 3 ≠ 0)
    (hu : (u:ℤ) ≡ (v:ℤ)*r [ZMOD 288]) (hw : (w:ℤ) ≡ (v:ℤ)*s [ZMOD 288]) :
    (r+s) % 3 ≠ 0 := by
  intro h
  have hd : (3:ℤ) ∣ 288 := by decide
  have h₁ := (hu.add hw).of_dvd hd
  rw [← mul_add] at h₁
  have e : r+s ≡ 0 [ZMOD 3] := h
  have h₂ : ((u:ℤ)+w) ≡ 0 [ZMOD 3] := by
    simpa using h₁.trans ((Int.ModEq.refl (v:ℤ)).mul e)
  exact hnz (by change ((u:ℤ)+w)%3 = 0 at h₂; omega)

private structure Rule where
  test : ℤ → ℤ → Bool
  sound : ∀ {n u v w : ℕ} {r s : ℤ}, NoRepair n → Norm n u v w → Prim u v w →
    v % 6 = 5 → w % 10 = 9 → (u:ℤ) ≡ (v:ℤ)*r [ZMOD 288] →
    (w:ℤ) ≡ (v:ℤ)*s [ZMOD 288] → 0 < v → 0 < w → test r s = true → False

private def Rule.ready (m : Move) (h : m.valid) : Rule where
  test r s := decide (m.fits r s ∧ m.ready r s)
  sound := by
    intro n u v w r s no hn hp hv hw hu' hw' _ _ htest
    obtain ⟨hf, hr⟩ := of_decide_eq_true htest
    exact (forced_move no hn hp hv hw hu' hw' h hf).2 hr

private def Rule.signs (ms : List Move) (valid : ∀ m ∈ ms, m.valid)
    (impossible : ∀ u v w : ℤ, 0 ≤ u → 0 < v → 0 < w →
      (∀ m ∈ ms, 0 ≤ m.a.eval u v w ∧ 0 ≤ m.b.eval u v w ∧ 0 ≤ m.c.eval u v w) → False) :
    Rule where
  test r s := ms.all fun m => decide (m.fits r s)
  sound := by
    intro n u v w r s no hn hp hv hw hu' hw' vpos wpos htest
    apply impossible u v w (by omega) (by omega) (by omega)
    intro m hm
    have hf := of_decide_eq_true (List.all_eq_true.mp htest m hm)
    exact (forced_move no hn hp hv hw hu' hw' (valid m hm) hf).1

/- The finite residue check uses normalized residues modulo 288.
Each rule either makes the sum of the first and third coordinates divisible by three,
or yields incompatible sign inequalities. -/

private def move0 : Move := ⟨3, ⟨-2, 0, -1⟩, ⟨0, 3, 0⟩, ⟨5, 0, -2⟩⟩
private def move1 : Move := ⟨2, ⟨1, 1, 0⟩, ⟨3, -1, 0⟩, ⟨0, 0, 2⟩⟩
private def move2 : Move := ⟨4, ⟨-4, 0, 0⟩, ⟨0, 1, 3⟩, ⟨0, 5, -1⟩⟩
private def move3 : Move := ⟨6, ⟨-2, -2, -2⟩, ⟨6, 3, -3⟩, ⟨10, -5, 1⟩⟩
private def move4 : Move := ⟨6, ⟨-2, 2, -2⟩, ⟨-6, 3, 3⟩, ⟨10, 5, 1⟩⟩
private def move5 : Move := ⟨6, ⟨2, -2, -2⟩, ⟨-6, 3, -3⟩, ⟨-10, -5, 1⟩⟩
private def move6 : Move := ⟨3, ⟨2, 0, 1⟩, ⟨0, 3, 0⟩, ⟨5, 0, -2⟩⟩
private def move7 : Move := ⟨12, ⟨-4, 1, 5⟩, ⟨12, -9, 3⟩, ⟨20, 10, 2⟩⟩
private def move8 : Move := ⟨4, ⟨4, 0, 0⟩, ⟨0, 1, 3⟩, ⟨0, 5, -1⟩⟩
private def move9 : Move := ⟨4, ⟨-4, 0, 0⟩, ⟨0, 1, -3⟩, ⟨0, -5, -1⟩⟩
private def move10 : Move := ⟨24, ⟨8, 13, -1⟩, ⟨-24, 3, -15⟩, ⟨-40, 10, 14⟩⟩
private def move11 : Move := ⟨12, ⟨8, 5, -1⟩, ⟨0, 3, 9⟩, ⟨20, -10, 2⟩⟩
private def move12 : Move := ⟨12, ⟨-4, 4, 4⟩, ⟨12, 9, -3⟩, ⟨20, -5, 7⟩⟩
private def move13 : Move := ⟨12, ⟨-8, 5, 1⟩, ⟨0, 3, -9⟩, ⟨20, 10, 2⟩⟩
private def move14 : Move := ⟨8, ⟨8, 0, 0⟩, ⟨0, -7, 3⟩, ⟨0, -5, -7⟩⟩
private def move15 : Move := ⟨8, ⟨-8, 0, 0⟩, ⟨0, -7, -3⟩, ⟨0, 5, -7⟩⟩
private def move16 : Move := ⟨12, ⟨-8, 5, -1⟩, ⟨0, 3, 9⟩, ⟨-20, -10, 2⟩⟩
private def move17 : Move := ⟨24, ⟨16, 5, 7⟩, ⟨0, -21, 9⟩, ⟨-40, 10, 14⟩⟩
private def move18 : Move := ⟨8, ⟨8, 0, 0⟩, ⟨0, -7, -3⟩, ⟨0, 5, -7⟩⟩
private def move19 : Move := ⟨24, ⟨-8, -12, -4⟩, ⟨36, -3, -9⟩, ⟨20, -15, 19⟩⟩
private def move20 : Move := ⟨24, ⟨16, 5, -7⟩, ⟨0, -21, -9⟩, ⟨40, -10, 14⟩⟩
private def move21 : Move := ⟨24, ⟨-8, -12, -4⟩, ⟨-24, -3, 15⟩, ⟨-40, 15, -11⟩⟩
private def move22 : Move := ⟨8, ⟨4, 1, 3⟩, ⟨12, -1, -3⟩, ⟨0, 10, -2⟩⟩
private def move23 : Move := ⟨24, ⟨16, 0, 8⟩, ⟨15, -21, -6⟩, ⟨-35, -15, 14⟩⟩
private def move24 : Move := ⟨24, ⟨8, 12, 4⟩, ⟨-24, -3, 15⟩, ⟨-40, 15, -11⟩⟩
private def move25 : Move := ⟨24, ⟨8, -8, 8⟩, ⟨39, 3, -6⟩, ⟨5, 25, 14⟩⟩
private def move26 : Move := ⟨6, ⟨-2, -2, -2⟩, ⟨9, -3, 0⟩, ⟨5, 5, -4⟩⟩
private def move27 : Move := ⟨6, ⟨2, 2, 2⟩, ⟨9, -3, 0⟩, ⟨5, 5, -4⟩⟩
private def move28 : Move := ⟨8, ⟨4, 4, 0⟩, ⟨3, -1, 6⟩, ⟨15, -5, -2⟩⟩
private def move29 : Move := ⟨8, ⟨-4, -4, 0⟩, ⟨3, -1, -6⟩, ⟨-15, 5, -2⟩⟩
private def move30 : Move := ⟨8, ⟨-4, -4, 0⟩, ⟨3, -1, 6⟩, ⟨15, -5, -2⟩⟩
private def move31 : Move := ⟨12, ⟨4, -4, -4⟩, ⟨3, -9, 6⟩, ⟨25, 5, 2⟩⟩
private def move32 : Move := ⟨24, ⟨-1, -5, 10⟩, ⟨-15, 21, 6⟩, ⟨50, 10, 4⟩⟩
private def move33 : Move := ⟨12, ⟨-4, 4, -4⟩, ⟨3, -9, -6⟩, ⟨-25, -5, 2⟩⟩
private def move34 : Move := ⟨24, ⟨7, -13, 2⟩, ⟨9, -3, -18⟩, ⟨50, 10, 4⟩⟩
private def move35 : Move := ⟨24, ⟨7, -13, -2⟩, ⟨9, -3, 18⟩, ⟨-50, -10, 4⟩⟩
private def move36 : Move := ⟨24, ⟨-8, 8, 8⟩, ⟨36, -3, 9⟩, ⟨20, 25, -11⟩⟩
private def move37 : Move := ⟨24, ⟨8, 8, 8⟩, ⟨-36, -3, 9⟩, ⟨-20, 25, -11⟩⟩
private def move38 : Move := ⟨12, ⟨4, 4, 4⟩, ⟨-12, 9, -3⟩, ⟨-20, -5, 7⟩⟩
private def move39 : Move := ⟨24, ⟨8, -8, -8⟩, ⟨36, -3, 9⟩, ⟨20, 25, -11⟩⟩
private def move40 : Move := ⟨4, ⟨4, 0, 0⟩, ⟨0, 1, -3⟩, ⟨0, -5, -1⟩⟩
private def move41 : Move := ⟨24, ⟨-8, 8, 8⟩, ⟨39, 3, 6⟩, ⟨-5, -25, 14⟩⟩
private def move42 : Move := ⟨12, ⟨-8, 0, -4⟩, ⟨15, 3, -6⟩, ⟨-5, 15, 2⟩⟩
private def move43 : Move := ⟨12, ⟨4, -4, 4⟩, ⟨12, 9, 3⟩, ⟨-20, 5, 7⟩⟩
private def move44 : Move := ⟨6, ⟨2, 3, 1⟩, ⟨6, -3, 3⟩, ⟨10, 0, -4⟩⟩
private def move45 : Move := ⟨24, ⟨23, 3, -2⟩, ⟨9, -3, 18⟩, ⟨-10, 30, 4⟩⟩
private def move46 : Move := ⟨8, ⟨4, 4, 0⟩, ⟨3, -1, -6⟩, ⟨-15, 5, -2⟩⟩
private def move47 : Move := ⟨24, ⟨8, -8, -8⟩, ⟨39, 3, 6⟩, ⟨-5, -25, 14⟩⟩
private def move48 : Move := ⟨24, ⟨8, 12, 4⟩, ⟨36, -3, -9⟩, ⟨20, -15, 19⟩⟩
private def move49 : Move := ⟨24, ⟨-8, 8, -8⟩, ⟨39, 3, -6⟩, ⟨5, 25, 14⟩⟩

private def rule0 : Rule := Rule.ready move0 (by decide)
private def rule1 : Rule := Rule.signs [move1, move2]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move1 (by simp)
    have h1 := h move2 (by simp)
    simp only [move1, move2, Row.eval] at h0 h1
    omega)
private def rule2 : Rule := Rule.signs [move3]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move3 (by simp)
    simp only [move3, Row.eval] at h0
    omega)
private def rule3 : Rule := Rule.ready move4 (by decide)
private def rule4 : Rule := Rule.ready move5 (by decide)
private def rule5 : Rule := Rule.ready move6 (by decide)
private def rule6 : Rule := Rule.ready move7 (by decide)
private def rule7 : Rule := Rule.ready move8 (by decide)
private def rule8 : Rule := Rule.ready move3 (by decide)
private def rule9 : Rule := Rule.ready move9 (by decide)
private def rule10 : Rule := Rule.ready move10 (by decide)
private def rule11 : Rule := Rule.ready move11 (by decide)
private def rule12 : Rule := Rule.ready move12 (by decide)
private def rule13 : Rule := Rule.ready move13 (by decide)
private def rule14 : Rule := Rule.ready move14 (by decide)
private def rule15 : Rule := Rule.ready move2 (by decide)
private def rule16 : Rule := Rule.ready move15 (by decide)
private def rule17 : Rule := Rule.ready move16 (by decide)
private def rule18 : Rule := Rule.ready move17 (by decide)
private def rule19 : Rule := Rule.signs [move18]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move18 (by simp)
    simp only [move18, Row.eval] at h0
    omega)
private def rule20 : Rule := Rule.signs [move5]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move5 (by simp)
    simp only [move5, Row.eval] at h0
    omega)
private def rule21 : Rule := Rule.ready move19 (by decide)
private def rule22 : Rule := Rule.ready move20 (by decide)
private def rule23 : Rule := Rule.ready move1 (by decide)
private def rule24 : Rule := Rule.signs [move21]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move21 (by simp)
    simp only [move21, Row.eval] at h0
    omega)
private def rule25 : Rule := Rule.signs [move6, move2]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move6 (by simp)
    have h1 := h move2 (by simp)
    simp only [move6, move2, Row.eval] at h0 h1
    omega)
private def rule26 : Rule := Rule.ready move22 (by decide)
private def rule27 : Rule := Rule.ready move23 (by decide)
private def rule28 : Rule := Rule.signs [move1, move24]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move1 (by simp)
    have h1 := h move24 (by simp)
    simp only [move1, move24, Row.eval] at h0 h1
    omega)
private def rule29 : Rule := Rule.ready move25 (by decide)
private def rule30 : Rule := Rule.ready move26 (by decide)
private def rule31 : Rule := Rule.ready move27 (by decide)
private def rule32 : Rule := Rule.ready move28 (by decide)
private def rule33 : Rule := Rule.ready move29 (by decide)
private def rule34 : Rule := Rule.signs [move30]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move30 (by simp)
    simp only [move30, Row.eval] at h0
    omega)
private def rule35 : Rule := Rule.ready move31 (by decide)
private def rule36 : Rule := Rule.ready move32 (by decide)
private def rule37 : Rule := Rule.ready move33 (by decide)
private def rule38 : Rule := Rule.ready move34 (by decide)
private def rule39 : Rule := Rule.ready move35 (by decide)
private def rule40 : Rule := Rule.signs [move33]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move33 (by simp)
    simp only [move33, Row.eval] at h0
    omega)
private def rule41 : Rule := Rule.ready move36 (by decide)
private def rule42 : Rule := Rule.ready move37 (by decide)
private def rule43 : Rule := Rule.ready move38 (by decide)
private def rule44 : Rule := Rule.signs [move9]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move9 (by simp)
    simp only [move9, Row.eval] at h0
    omega)
private def rule45 : Rule := Rule.ready move18 (by decide)
private def rule46 : Rule := Rule.ready move39 (by decide)
private def rule47 : Rule := Rule.signs [move40]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move40 (by simp)
    simp only [move40, Row.eval] at h0
    omega)
private def rule48 : Rule := Rule.ready move41 (by decide)
private def rule49 : Rule := Rule.ready move30 (by decide)
private def rule50 : Rule := Rule.ready move42 (by decide)
private def rule51 : Rule := Rule.signs [move29]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move29 (by simp)
    simp only [move29, Row.eval] at h0
    omega)
private def rule52 : Rule := Rule.ready move43 (by decide)
private def rule53 : Rule := Rule.signs [move28, move38]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move28 (by simp)
    have h1 := h move38 (by simp)
    simp only [move28, move38, Row.eval] at h0 h1
    omega)
private def rule54 : Rule := Rule.signs [move44, move25, move24]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move44 (by simp)
    have h1 := h move25 (by simp)
    have h2 := h move24 (by simp)
    simp only [move44, move25, move24, Row.eval] at h0 h1 h2
    omega)
private def rule55 : Rule := Rule.signs [move27, move38, move41]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move27 (by simp)
    have h1 := h move38 (by simp)
    have h2 := h move41 (by simp)
    simp only [move27, move38, move41, Row.eval] at h0 h1 h2
    omega)
private def rule56 : Rule := Rule.ready move45 (by decide)
private def rule57 : Rule := Rule.signs [move46]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    decide)
  (by
    intro u v w up vp wp h
    have h0 := h move46 (by simp)
    simp only [move46, Row.eval] at h0
    omega)
private def rule58 : Rule := Rule.signs [move38, move47]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move38 (by simp)
    have h1 := h move47 (by simp)
    simp only [move38, move47, Row.eval] at h0 h1
    omega)
private def rule59 : Rule := Rule.ready move48 (by decide)
private def rule60 : Rule := Rule.signs [move7, move32, move49]
  (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide)
  (by
    intro u v w up vp wp h
    have h0 := h move7 (by simp)
    have h1 := h move32 (by simp)
    have h2 := h move49 (by simp)
    simp only [move7, move32, move49, Row.eval] at h0 h1 h2
    omega)

private def rules : List Rule := [
  rule23, rule0, rule30, rule5, rule7, rule15, rule4, rule31, rule9,
  rule8, rule32, rule26, rule33, rule16, rule37, rule14, rule13, rule49,
  rule20, rule3, rule25, rule12, rule6, rule36, rule10, rule50, rule38,
  rule1, rule18, rule35, rule17, rule41, rule45, rule42, rule44, rule29,
  rule39, rule43, rule52, rule48, rule47, rule2, rule34, rule40, rule11,
  rule46, rule51, rule57, rule19, rule27, rule22, rule24, rule21, rule28,
  rule53, rule56, rule58, rule60, rule59, rule55, rule54]

private def covered (i : Fin 72) (j : Fin 144) : Bool :=
  let r := resU i
  let s := resW j
  decide ((r+s)%3 = 0 ∨ (r = 1 ∧ (s%144 = 1 ∨ s%144 = 3))) ||
    rules.any (fun rule => rule.test r s)

private def coveredAt (k : ℕ) (hk : k < 72) (j₁ j₂ : Fin 12) : Bool :=
  covered ⟨k, hk⟩ ⟨12 * j₁.val + j₂.val, by omega⟩

private lemma covRow (a : ℕ) (ha : a + 3 ≤ 72)
    (h0 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (a + i.val) (by omega) j₁ j₂ = true) :
    ∀ i : Fin 3, ∀ j : Fin 144, covered ⟨a + i.val, by omega⟩ j = true := by
  intro i ⟨j, hj⟩
  have h1 := h0 i ⟨j / 12, by omega⟩ ⟨j % 12, Nat.mod_lt _ (by decide)⟩
  have heq : (⟨12 * (j / 12) + j % 12, by omega⟩ : Fin 144) = ⟨j, hj⟩ := by
    ext
    exact Nat.div_add_mod j 12
  simpa only [coveredAt, heq] using h1

private lemma covB0 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (0 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB1 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (3 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB2 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (6 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB3 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (9 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB4 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (12 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB5 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (15 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB6 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (18 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB7 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (21 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB8 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (24 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB9 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (27 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB10 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (30 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB11 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (33 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB12 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (36 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB13 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (39 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB14 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (42 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB15 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (45 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB16 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (48 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB17 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (51 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB18 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (54 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB19 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (57 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB20 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (60 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB21 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (63 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB22 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (66 + i.val) (by omega) j₁ j₂ = true := by decide
private lemma covB23 : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 12, coveredAt (69 + i.val) (by omega) j₁ j₂ = true := by decide

private theorem coverage : ∀ i : Fin 72, ∀ j : Fin 144, covered i j = true := by
  intro ⟨i, hi⟩ j
  by_cases h0 : i < 3
  · have h := covRow 0 (by omega) covB0 ⟨i - 0, by omega⟩ j; have he : (⟨0 + (⟨i - 0, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
  ·
    by_cases h1 : i < 6
    · have h := covRow 3 (by omega) covB1 ⟨i - 3, by omega⟩ j; have he : (⟨3 + (⟨i - 3, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
    ·
      by_cases h2 : i < 9
      · have h := covRow 6 (by omega) covB2 ⟨i - 6, by omega⟩ j; have he : (⟨6 + (⟨i - 6, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
      ·
        by_cases h3 : i < 12
        · have h := covRow 9 (by omega) covB3 ⟨i - 9, by omega⟩ j; have he : (⟨9 + (⟨i - 9, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
        ·
          by_cases h4 : i < 15
          · have h := covRow 12 (by omega) covB4 ⟨i - 12, by omega⟩ j; have he : (⟨12 + (⟨i - 12, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
          ·
            by_cases h5 : i < 18
            · have h := covRow 15 (by omega) covB5 ⟨i - 15, by omega⟩ j; have he : (⟨15 + (⟨i - 15, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
            ·
              by_cases h6 : i < 21
              · have h := covRow 18 (by omega) covB6 ⟨i - 18, by omega⟩ j; have he : (⟨18 + (⟨i - 18, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
              ·
                by_cases h7 : i < 24
                · have h := covRow 21 (by omega) covB7 ⟨i - 21, by omega⟩ j; have he : (⟨21 + (⟨i - 21, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                ·
                  by_cases h8 : i < 27
                  · have h := covRow 24 (by omega) covB8 ⟨i - 24, by omega⟩ j; have he : (⟨24 + (⟨i - 24, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                  ·
                    by_cases h9 : i < 30
                    · have h := covRow 27 (by omega) covB9 ⟨i - 27, by omega⟩ j; have he : (⟨27 + (⟨i - 27, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                    ·
                      by_cases h10 : i < 33
                      · have h := covRow 30 (by omega) covB10 ⟨i - 30, by omega⟩ j; have he : (⟨30 + (⟨i - 30, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                      ·
                        by_cases h11 : i < 36
                        · have h := covRow 33 (by omega) covB11 ⟨i - 33, by omega⟩ j; have he : (⟨33 + (⟨i - 33, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                        ·
                          by_cases h12 : i < 39
                          · have h := covRow 36 (by omega) covB12 ⟨i - 36, by omega⟩ j; have he : (⟨36 + (⟨i - 36, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                          ·
                            by_cases h13 : i < 42
                            · have h := covRow 39 (by omega) covB13 ⟨i - 39, by omega⟩ j; have he : (⟨39 + (⟨i - 39, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                            ·
                              by_cases h14 : i < 45
                              · have h := covRow 42 (by omega) covB14 ⟨i - 42, by omega⟩ j; have he : (⟨42 + (⟨i - 42, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                              ·
                                by_cases h15 : i < 48
                                · have h := covRow 45 (by omega) covB15 ⟨i - 45, by omega⟩ j; have he : (⟨45 + (⟨i - 45, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                ·
                                  by_cases h16 : i < 51
                                  · have h := covRow 48 (by omega) covB16 ⟨i - 48, by omega⟩ j; have he : (⟨48 + (⟨i - 48, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                  ·
                                    by_cases h17 : i < 54
                                    · have h := covRow 51 (by omega) covB17 ⟨i - 51, by omega⟩ j; have he : (⟨51 + (⟨i - 51, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                    ·
                                      by_cases h18 : i < 57
                                      · have h := covRow 54 (by omega) covB18 ⟨i - 54, by omega⟩ j; have he : (⟨54 + (⟨i - 54, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                      ·
                                        by_cases h19 : i < 60
                                        · have h := covRow 57 (by omega) covB19 ⟨i - 57, by omega⟩ j; have he : (⟨57 + (⟨i - 57, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                        ·
                                          by_cases h20 : i < 63
                                          · have h := covRow 60 (by omega) covB20 ⟨i - 60, by omega⟩ j; have he : (⟨60 + (⟨i - 60, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                          ·
                                            by_cases h21 : i < 66
                                            · have h := covRow 63 (by omega) covB21 ⟨i - 63, by omega⟩ j; have he : (⟨63 + (⟨i - 63, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                            ·
                                              by_cases h22 : i < 69
                                              · have h := covRow 66 (by omega) covB22 ⟨i - 66, by omega⟩ j; have he : (⟨66 + (⟨i - 66, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h
                                              ·
                                                have h := covRow 69 (by omega) covB23 ⟨i - 69, by omega⟩ j; have he : (⟨69 + (⟨i - 69, by omega⟩ : Fin 3).val, by omega⟩ : Fin 72) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega); simpa only [he] using h

private theorem confined {n u v w : ℕ} (no : NoRepair n) (hn : Norm n u v w)
    (hp : Prim u v w) (defects : Defects u v w) : Axis 1 u v w ∨ Axis 3 u v w := by
  obtain ⟨hv, hw, h4, h3⟩ := defects
  obtain ⟨i, j, hu', hw'⟩ := normalize (w := w) hv h4 (by omega)
  have hc := coverage i j
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (hzero | ⟨he, hcases⟩) | hr
  · exact (normalization_guard h3 hu' hw' hzero).elim
  · have hh (k : ℕ) (hk : resW j % 144 = (k:ℤ) % 144) : Axis k u v w := by
      have ha : (u:ℤ) ≡ (v:ℤ) [ZMOD 288] := by simpa only [he, mul_one] using hu'
      have hs : resW j ≡ (k:ℤ) [ZMOD 144] := hk
      have hb := (hw'.of_dvd (by decide : (144:ℤ) ∣ 288)).trans
        ((Int.ModEq.refl (v:ℤ)).mul hs)
      exact ⟨ha, by simpa only [mul_comm] using hb⟩
    exact hcases.imp (fun h => hh 1 h) (fun h => hh 3 h)
  · obtain ⟨rule, _, ht⟩ := List.any_eq_true.mp hr
    exact (rule.sound no hn hp hv hw hu' hw' (by omega) (by omega) ht).elim

private def AxisState (n k u v w : ℕ) : Prop :=
  Norm n u v w ∧ Prim u v w ∧ Defects u v w ∧ Axis k u v w

private def Move.image (m : Move) (u v w x y z : ℕ) : Prop :=
  (m.d:ℤ)*x = m.a.eval u v w ∧
  (m.d:ℤ)*y = m.b.eval u v w ∧
  (m.d:ℤ)*z = m.c.eval u v w

private def Move.fixes (m : Move) (k : ℕ) : Prop :=
  m.a.eval 1 1 k = (m.d:ℤ) ∧ m.b.eval 1 1 k = (m.d:ℤ) ∧
  m.c.eval 1 1 k = (m.d:ℤ)*k

private instance (m : Move) (k : ℕ) : Decidable (m.fixes k) := by
  unfold Move.fixes
  infer_instance

private theorem axis_step {n k u v w : ℕ} {m : Move} (no : NoRepair n)
    (hk : k = 1 ∨ k = 3) (hm : m.valid) (hdiv : (m.d:ℤ)*12 ∣ 144)
    (hfix : m.fixes k) (start : AxisState n k u v w) :
    ∃ x y z, AxisState n k x y z ∧ m.image u v w x y z := by
  obtain ⟨hn, hp, ⟨hv, hw, _, _⟩, huv, hwv⟩ := start
  obtain ⟨f₁, f₂, f₃⟩ := hfix
  have ud : (u:ℤ) ≡ (v:ℤ)*1 [ZMOD 144] := by
    simpa only [mul_one] using huv.of_dvd (by decide : (144:ℤ) ∣ 288)
  have wd : (w:ℤ) ≡ (v:ℤ)*(k:ℤ) [ZMOD 144] := by simpa only [mul_comm] using hwv
  have d0 : (m.d:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm.1)
  have step (row : Row) (j : ℤ)
      (fix : row.eval 1 1 k = (m.d:ℤ)*j) :
      ∃ a : ℤ, (m.d:ℤ)*a = row.eval u v w ∧ a ≡ (v:ℤ)*j [ZMOD 12] := by
    have e : (m.d:ℤ) ∣ row.eval 1 1 k := ⟨j, fix⟩
    obtain ⟨a, ha, he⟩ := eval_div hm.1 hdiv e (eval_mod row ud wd)
    rw [fix, Int.mul_ediv_cancel_left j d0] at he
    exact ⟨a, ha, he⟩
  obtain ⟨a, ha, ae⟩ := step m.a 1 (by simpa only [mul_one] using f₁)
  obtain ⟨b, hb, be⟩ := step m.b 1 (by simpa only [mul_one] using f₂)
  obtain ⟨c, hc, ce⟩ := step m.c k f₃
  simp only [mul_one] at ae be
  have ao := ae.of_dvd (by decide : (2:ℤ) ∣ 12)
  have bo := be.of_dvd (by decide : (2:ℤ) ∣ 12)
  have co := ce.of_dvd (by decide : (2:ℤ) ∣ 12)
  have b3 := be.of_dvd (by decide : (3:ℤ) ∣ 12)
  have ab := (ae.trans be.symm).of_dvd (by decide : (4:ℤ) ∣ 12)
  have ao' : a % 2 = 1 := by change a%2 = (v:ℤ)%2 at ao; omega
  have bo' : b % 2 = 1 := by change b%2 = (v:ℤ)%2 at bo; omega
  have co' : c % 2 = 1 := by
    change c%2 = ((v:ℤ)*(k:ℤ))%2 at co
    rcases hk with rfl | rfl <;> omega
  have b3' : b % 3 = 2 := by change b%3 = (v:ℤ)%3 at b3; omega
  have c5 : c % 5 = 4 := by have := move_w_residue hm hc; omega
  have ⟨q, prim⟩ := move_norm_prim hm hn hp ha hb hc
  obtain ⟨ap, bp, cp, _⟩ := noRepair_signs no q prim ao' bo' co' b3' c5 ab
  have ad := Int.natAbs_of_nonneg ap
  have bd := Int.natAbs_of_nonneg bp
  have cd := Int.natAbs_of_nonneg cp
  have df := no _ _ _ q prim (ElementaryChambers.natAbs_odd ao')
    (ElementaryChambers.natAbs_odd bo') (ElementaryChambers.natAbs_odd co')
  have ax := confined no q prim df
  have same (l : ℕ) (hl : l = 1 ∨ l = 3)
      (h : Axis l a.natAbs b.natAbs c.natAbs) : k = l := by
    have e := h.2.of_dvd (by decide : (3:ℤ) ∣ 144)
    have e' := ce.of_dvd (by decide : (3:ℤ) ∣ 12)
    change (c.natAbs:ℤ)%3 = ((l:ℤ)*(b.natAbs:ℤ))%3 at e
    change c%3 = ((v:ℤ)*(k:ℤ))%3 at e'
    rw [bd, cd] at e
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> omega
  have ax' : Axis k a.natAbs b.natAbs c.natAbs := by
    rcases ax with h | h
    · exact (same 1 (Or.inl rfl) h).symm ▸ h
    · exact (same 3 (Or.inr rfl) h).symm ▸ h
  exact ⟨_, _, _, ⟨q, prim, df, ax'⟩, by simpa only [Move.image, ad, bd, cd] using And.intro ha (And.intro hb hc)⟩

private def deltaU (u v _ : ℕ) : ℤ := (u:ℤ)-v
private def deltaW (k _ v w : ℕ) : ℤ := (w:ℤ)-(k:ℤ)*v

private theorem recurrence_zero {d t : ℕ} (hd : 1 < d) (cop : Nat.Coprime d t)
    {P : ℕ → ℕ → ℕ → Prop} (e : ℕ → ℕ → ℕ → ℤ)
    (step : ∀ u v w, P u v w → ∃ x y z x' y' z', P x y z ∧ P x' y' z' ∧
      -(t:ℤ)*e u v w = (d:ℤ)*(e x y z + e x' y' z')) :
    ∀ u v w, P u v w → e u v w = 0 := by
  have hpow (j : ℕ) : ∀ u v w, P u v w → (d:ℤ)^j ∣ e u v w := by
    induction j with
    | zero => intro u v w _; simp
    | succ j ih =>
      intro u v w h
      obtain ⟨x, y, z, x', y', z', hp, hp', hr⟩ := step u v w h
      have hm : (d:ℤ)^(j+1) ∣ -(t:ℤ)*e u v w := by
        rw [hr, pow_succ, mul_comm ((d:ℤ)^j)]
        exact mul_dvd_mul_left _ (dvd_add (ih _ _ _ hp) (ih _ _ _ hp'))
      rw [neg_mul, dvd_neg] at hm
      apply Int.dvd_of_dvd_mul_right_of_gcd_one hm
      have cp := (cop.pow_left (j+1)).gcd_eq_one
      rw [← Nat.cast_pow]
      exact cp
  intro u v w h
  let j := (e u v w).natAbs
  have hj : j < d^j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
  have dv := hpow j u v w h
  rw [← Nat.cast_pow] at dv
  have dv' : d^j ∣ j := Int.ofNat_dvd_left.mp dv
  by_contra he
  have hj0 : 0 < j := Int.natAbs_pos.mpr he
  exact (not_le_of_gt hj) (Nat.le_of_dvd hj0 dv')

private def rotOne : Move := ⟨6, ⟨2, 2, 2⟩, ⟨9, -3, 0⟩, ⟨5, 5, -4⟩⟩
private def invOne : Move := ⟨6, ⟨2, 3, 1⟩, ⟨6, -3, 3⟩, ⟨10, 0, -4⟩⟩
private def rotThree : Move := ⟨12, ⟨-4, 4, 4⟩, ⟨3, -9, 6⟩, ⟨25, 5, 2⟩⟩
private def invThree : Move := ⟨12, ⟨-4, 1, 5⟩, ⟨12, -9, 3⟩, ⟨20, 10, 2⟩⟩

private theorem axis_one_exact {n u v w : ℕ} (no : NoRepair n) (h : AxisState n 1 u v w) :
    u = v ∧ w = v := by
  have step (a b c : ℕ) (st : AxisState n 1 a b c) :
      ∃ x y z x' y' z', AxisState n 1 x y z ∧ AxisState n 1 x' y' z' ∧
        -(11:ℤ)*deltaU a b c = 6*(deltaU x y z + deltaU x' y' z') ∧
        -(11:ℤ)*deltaW 1 a b c = 6*(deltaW 1 x y z + deltaW 1 x' y' z') := by
    obtain ⟨x, y, z, p, hm⟩ := axis_step no (Or.inl rfl) (m := rotOne)
      (by decide) (by decide) (by decide) st
    obtain ⟨x', y', z', p', hm'⟩ := axis_step no (Or.inl rfl) (m := invOne)
      (by decide) (by decide) (by decide) st
    refine ⟨x, y, z, x', y', z', p, p', ?_, ?_⟩
    all_goals
      simp only [Move.image, rotOne, invOne, Row.eval] at hm hm'
      simp only [deltaU, deltaW, Nat.cast_one, one_mul]
      omega
  have eu := recurrence_zero (d := 6) (t := 11) (by decide) (by decide) deltaU
    (fun a b c st => by
      obtain ⟨x, y, z, x', y', z', p, p', e, _⟩ := step a b c st
      exact ⟨x, y, z, x', y', z', p, p', e⟩) u v w h
  have ew := recurrence_zero (d := 6) (t := 11) (by decide) (by decide) (deltaW 1)
    (fun a b c st => by
      obtain ⟨x, y, z, x', y', z', p, p', _, e⟩ := step a b c st
      exact ⟨x, y, z, x', y', z', p, p', e⟩) u v w h
  simp only [deltaU, deltaW, Nat.cast_one, one_mul] at eu ew
  omega

private theorem axis_three_exact {n u v w : ℕ} (no : NoRepair n)
    (h : AxisState n 3 u v w) : u = v ∧ w = 3*v := by
  have step (a b c : ℕ) (st : AxisState n 3 a b c) :
      ∃ x y z x' y' z', AxisState n 3 x y z ∧ AxisState n 3 x' y' z' ∧
        -(23:ℤ)*deltaU a b c = 12*(deltaU x y z + deltaU x' y' z') ∧
        -(23:ℤ)*deltaW 3 a b c = 12*(deltaW 3 x y z + deltaW 3 x' y' z') := by
    obtain ⟨x, y, z, p, hm⟩ := axis_step no (Or.inr rfl) (m := rotThree)
      (by decide) (by decide) (by decide) st
    obtain ⟨x', y', z', p', hm'⟩ := axis_step no (Or.inr rfl) (m := invThree)
      (by decide) (by decide) (by decide) st
    refine ⟨x, y, z, x', y', z', p, p', ?_, ?_⟩
    all_goals
      simp only [Move.image, rotThree, invThree, Row.eval] at hm hm'
      simp only [deltaU, deltaW]
      omega
  have eu := recurrence_zero (d := 12) (t := 23) (by decide) (by decide) deltaU
    (fun a b c st => by
      obtain ⟨x, y, z, x', y', z', p, p', e, _⟩ := step a b c st
      exact ⟨x, y, z, x', y', z', p, p', e⟩) u v w h
  have ew := recurrence_zero (d := 12) (t := 23) (by decide) (by decide) (deltaW 3)
    (fun a b c st => by
      obtain ⟨x, y, z, x', y', z', p, p', _, e⟩ := step a b c st
      exact ⟨x, y, z, x', y', z', p, p', e⟩) u v w h
  simp only [deltaU, deltaW] at eu ew
  omega

private theorem odd_residues {n u v w : ℕ} (h : Norm n u v w)
    (hv : v % 2 = 1) (hw : w % 2 = 1) :
    (v % 6 = 1 ∨ v % 6 = 5) ∧ (w % 10 = 1 ∨ w % 10 = 9) := by
  unfold Norm at h
  have v₃ : v^2 % 3 = 1 := by omega
  have w₅ : w^2 % 5 = 1 := by omega
  rw [Nat.pow_mod] at v₃ w₅
  have v₃' : v % 3 ≠ 0 := by
    intro e
    simp [e] at v₃
  have w₅' : w % 5 = 1 ∨ w % 5 = 4 := by
    have hlt := Nat.mod_lt w (by decide : 0 < 5)
    generalize w % 5 = r at w₅ hlt ⊢
    interval_cases r <;> norm_num at w₅ <;> decide
  exact ⟨by omega, by omega⟩

private theorem descent {n u v w : ℕ} (hn : Norm n u v w) (hp : Prim u v w)
    (hu : u % 2 = 1) (defects : Defects u v w) :
    ∃ x y z, Norm n x y z ∧ Prim x y z ∧ repRank n x y z < repRank n u v w := by
  by_contra stuck
  have no : NoRepair n := by
    intro x y z q pr xo yo zo
    by_contra missing
    obtain ⟨hv, hw, h4, h3⟩ := defects
    have vo : v % 2 = 1 := by omega
    have wo : w % 2 = 1 := by omega
    have before : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt u v w = 12 := by
      rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu vo wo]
      simp [hv, hw, h4, h3]
    obtain ⟨yclass, zclass⟩ := odd_residues q yo zo
    have after : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt x y z < 12 := by
      unfold Defects at missing
      rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd xo yo zo]
      split_ifs <;> omega
    exact stuck ⟨x, y, z, q, pr,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt q (by rw [before]; exact after)⟩
  have finish (k : ℕ) (eu : u = v) (ew : w = k*v) : False := by
    have dv : v ∣ u.gcd (v.gcd w) := by
      rw [eu, ew]
      exact Nat.dvd_gcd (dvd_refl _) (Nat.dvd_gcd (dvd_refl _) (dvd_mul_left _ _))
    change u.gcd (v.gcd w) = 1 at hp
    have e := Nat.dvd_one.mp (hp ▸ dv)
    have hv := defects.1
    omega
  rcases confined no hn hp defects with h | h
  · obtain ⟨eu, ew⟩ := axis_one_exact no ⟨hn, hp, defects, h⟩
    exact finish 1 eu (by simpa using ew)
  · obtain ⟨eu, ew⟩ := axis_three_exact no ⟨hn, hp, defects, h⟩
    exact finish 3 eu ew

end A287616Exterior

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro n u v w
  dsimp only
  intro hn hp hu hw hv h4 h3 _ _ _ _ _ _ _ _ _ _
  exact A287616Exterior.descent hn hp hu ⟨hv, hw, h4, h3⟩
