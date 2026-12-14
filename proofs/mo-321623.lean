import OMAStatements.S_mo_321623
import Mathlib
open OMA.S_mo_321623 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_321623.main := by
  intro S A P L hp hz hd x ⟨n,hn⟩
  have pos (a : A) (ha : (a : S → ℝ) x = 0) : 0 ≤ L x (a*a) := by
    have lim := hasDerivWithinAt_iff_tendsto_slope.mp (hd (a*a) x)
    have hs : Ici (0:ℝ) \ {0} = Ioi 0 := by ext t; simp
    rw [hs] at lim
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, hz, sub_zero]
    change 0 ≤ (P t (a*a) x - (a:S → ℝ) x * (a:S → ℝ) x) / t
    rw [ha,zero_mul,sub_zero]
    exact div_nonneg (hp t ht _ (fun y => mul_self_nonneg ((a:S → ℝ) y)) x) (le_of_lt ht)
  induction n with
  | zero => intro l hl; exact hn l (by omega)
  | succ n ih =>
    by_cases h : n < 2
    · intro l hl; exact hn l (by omega)
    apply ih
    intro l hl hvan
    by_cases hbig : n+1 < l.length
    · exact hn l hbig hvan
    cases l with
    | nil => simp at hl
    | cons a r =>
      have hr : r.length = n := by simp at hl hbig; omega
      have ha := hvan a (by simp)
      have hv : ∀ f ∈ r, (f:S → ℝ) x = 0 := fun f hf => hvan f (by simp [hf])
      have hr0 : (r.prod:S → ℝ) x = 0 := by
        cases r with
        | nil => simp at hr; omega
        | cons b s => change (b:S → ℝ) x * _ = 0; rw [hv b (by simp), zero_mul]
      have hs := hn (r++r) (by simp [hr]; omega) (by simpa using hv)
      rw [List.prod_append] at hs
      have bound (c : ℝ) : 0 ≤ L x (a*a) + 2*c*L x (a*r.prod) := by
        have hh := pos (a+c • r.prod) (by change (a:S → ℝ) x + c * (r.prod:S → ℝ) x = 0; simp [ha,hr0])
        have he : (a+c • r.prod)*(a+c • r.prod) = a*a + (2*c) • (a*r.prod) + c^2 • (r.prod*r.prod) := by ext y; change (_ + c * _) * (_ + c * _) = _ * _ + (2*c)*(_ * _) + c^2*(_ * _); ring
        rw [he] at hh
        simpa [map_add,map_smul,hs,smul_eq_mul,mul_assoc] using hh
      change L x (a*r.prod) = 0
      by_contra hh
      have hb := bound (-(L x (a*a)+1)/(2*L x (a*r.prod)))
      have he : 2 * (-(L x (a*a)+1)/(2*L x (a*r.prod))) * L x (a*r.prod) = -(L x (a*a)+1) := by field_simp
      linarith
