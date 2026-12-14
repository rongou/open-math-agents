import OMAStatements.S_mo_511051
import Mathlib
open OMA.S_mo_511051

theorem OMA.solution : type_of% @OMA.S_mo_511051.main := by
  intro p q hp hpq t
  dsimp only
  have hq : (0:ℝ) < q := by simp; omega
  let k := ⌊(q:ℝ)*t⌋
  have hk : (k:ℝ) ≤ q*t := Int.floor_le _
  have hk' : (q:ℝ)*t < k+1 := Int.lt_floor_add_one _
  let u := (t+((k:ℝ)+1)/q)/2
  have hut : t < u := by dsimp [u]; field_simp; nlinarith
  have hu : (q:ℝ)*u < k+1 := by dsimp [u]; field_simp; nlinarith
  refine ⟨u, ?_, ?_⟩
  · have F (n : ℤ) : ⌊(n:ℝ)*((p:ℝ)/q)+u⌋ = ⌊(n:ℝ)*((p:ℝ)/q)+t⌋ := by
      let m := ⌊(n:ℝ)*((p:ℝ)/q)+t⌋
      change _ = m
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · have hm : (m:ℝ) ≤ (n:ℝ)*((p:ℝ)/q)+t := Int.floor_le _
        linarith
      · have hm : (n:ℝ)*((p:ℝ)/q)+t < m+1 := Int.lt_floor_add_one _
        have hm' := mul_lt_mul_of_pos_right hm hq
        field_simp at hm' ⊢
        have I : n*(p:ℤ)+k < (m+1)*(q:ℤ) := by exact_mod_cast (by nlinarith : (n:ℝ)*p+k < ((m:ℝ)+1)*q)
        have J' : (n:ℝ)*p+k+1 ≤ ((m:ℝ)+1)*q := by exact_mod_cast (show n*(p:ℤ)+k+1 ≤ (m+1)*(q:ℤ) by omega)
        nlinarith
    funext n
    unfold word
    rw [F n, ← Int.cast_one, ← Int.cast_add, F (n+1)]
  · rintro ⟨a,b,h⟩
    have h' := congrArg (fun x : ℝ => x*q) h
    field_simp at h'
    have P : 0 < a*(q:ℤ)+b*(p:ℤ) := by exact_mod_cast (by nlinarith : (0:ℝ) < a*q+b*p)
    have Q : a*(q:ℤ)+b*(p:ℤ) < 1 := by exact_mod_cast (by nlinarith : (a:ℝ)*q+b*p < 1)
    omega

