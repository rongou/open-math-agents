import OMAStatements.S_mo_360061
import Mathlib

open OMA.S_mo_360061
open Polynomial

namespace OMA.P_mo_360061

lemma natSum_eq (m : Nat) (f : Fin m → Nat) : natSum m f = ∑ i, f i := by
  induction m with
  | zero => simp [natSum]
  | succ m ih => rw [natSum, ih, Fin.sum_univ_castSucc]; rfl

lemma part1 : Part1 := by
  intro g m δ H ⟨i, hi⟩
  rw [natSum_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at H
  refine ⟨by omega, i, by omega, ?_⟩
  intro j hj
  have hh : δ j ≤ ∑ x ∈ Finset.univ.erase i, δ x :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (δ x)) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  omega

lemma part2 : Part2 := by
  intro C h
  have H (d : Int) (hd : 1 ≤ d) : C.h1 d = 0 ∧ (C.h0 d : Int) = d := by
    have hv := C.h1_vanish d (by simpa [h] using hd)
    have hr := C.riemann_roch d
    rw [hv, h] at hr
    omega
  have h3 := H 3 (by norm_num)
  refine ⟨?_, ⟨by omega, h3.1⟩, ?_, ?_⟩
  · intro d hd
    have hh := H d (by exact_mod_cast hd)
    exact ⟨by omega, hh.1⟩
  · intro a b c h1 h2
    omega
  · rintro _ rfl
    have hh := H 1 (by norm_num)
    change C.h1 1 = 0 ∧ C.h0 1 = 1
    exact ⟨hh.1, by omega⟩

variable {k : Type} [Field k]

lemma finSum_eq {R : Type} [AddCommMonoid R] (n : Nat) (a : Nat → R) :
    finSum n a = ∑ i ∈ Finset.range (n+1), a i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

noncomputable def trunc (d : Nat) (f : OMA.S_mo_360061.Poly k) : Polynomial k :=
  finSum d (fun n => monomial n (f n))

lemma trunc_coeff (d : Nat) (f : OMA.S_mo_360061.Poly k) (n : Nat) :
    (trunc d f).coeff n = if n ≤ d then f n else 0 := by
  induction d with
  | zero => by_cases hn : n = 0 <;> simp [trunc, finSum, coeff_C, hn]
  | succ d ih =>
    change ((trunc d f) + monomial (d+1) (f (d+1))).coeff n = _
    rw [coeff_add, ih, coeff_monomial]
    by_cases hn : n ≤ d
    · simp [hn, show n ≤ d+1 by omega, show d+1 ≠ n by omega]
    · by_cases he : n = d+1
      · subst n; simp [hn]
      · simp [hn, Ne.symm he, show ¬ n ≤ d+1 by omega]

lemma trunc_deg (d : Nat) (f : OMA.S_mo_360061.Poly k) : (trunc d f).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp [trunc_coeff, show ¬ n ≤ d by omega]

lemma trunc_ok {d : Nat} {f : OMA.S_mo_360061.Poly k} (h : DegLe d f) : (trunc d f).coeff = f := by
  funext n
  rw [trunc_coeff]
  by_cases hn : n ≤ d
  · simp [hn]
  · simp [hn, h n (by omega)]

lemma deg_coeff {p : Polynomial k} {d : Nat} (h : p.natDegree ≤ d) : DegLe d p.coeff :=
  natDegree_le_iff_coeff_eq_zero.mp h

lemma trunc_inv {p : Polynomial k} {d : Nat} (h : p.natDegree ≤ d) : trunc d p.coeff = p :=
  Polynomial.ext (congrFun (trunc_ok (deg_coeff h)))

lemma seq_mul (p q : Polynomial k) :
    polyMul p.coeff q.coeff = (p*q).coeff := by
  funext n
  rw [polyMul, finSum_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]

lemma seq_pow (p : Polynomial k) (n : Nat) : polyPow p.coeff n = (p^n).coeff := by
  induction n with
  | zero => funext i; simp [polyPow, polyConst, coeff_one, eq_comm]
  | succ n ih => rw [polyPow, ih, seq_mul, pow_succ]

lemma seq_comp (d : Nat) (f : OMA.S_mo_360061.Poly k) (p : Polynomial k) :
    polyComp d f p.coeff = ((trunc d f).comp p).coeff := by
  induction d with
  | zero => funext n; simp [polyComp, trunc, finSum, polyConst, monomial_zero_left, C_comp, coeff_C, eq_comm]
  | succ d ih =>
    rw [polyComp, ih, seq_pow]
    funext n
    change _ = ((trunc d f + monomial (d+1) (f (d+1))).comp p).coeff n
    simp [polyAdd, polySmul, add_comp, monomial_comp, coeff_add, coeff_C_mul]

lemma seq_eval {d : Nat} {p : Polynomial k} (h : p.natDegree ≤ d) (t : k) :
    polyEval d p.coeff t = p.eval t := by
  rw [polyEval, finSum_eq, eval_eq_sum_range' (by omega : p.natDegree < d+1)]

lemma seq_deriv (p : Polynomial k) : polyDeriv p.coeff = p.derivative.coeff := by
  funext n
  simp [polyDeriv, coeff_derivative, mul_comm]

lemma decomp (u v : Polynomial k) (hu : u.Monic) (hv : v.Monic)
    (du : u.natDegree = 2) (dv : v.natDegree = 3) (d : Nat) (f : Polynomial k)
    (hf : f.natDegree ≤ d) :
    ∃ p q : Polynomial k, p.natDegree ≤ d ∧ q.natDegree ≤ d ∧
      ∃ b : k, f = p.comp u + v * q.comp u + C b * X := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hd : d ≤ 1
    · refine ⟨C (f.coeff 0), 0, by simp, by simp, f.coeff 1, ?_⟩
      have hh := f.as_sum_range' 2 (by omega)
      simpa [Finset.sum_range_succ, monomial_zero_left, monomial_one_right_eq_X_pow, C_mul_X_eq_monomial] using hh
    · let n := if d % 2 = 0 then d / 2 else (d-3) / 2
      let w := if d % 2 = 0 then u^n else v*u^n
      have hn : n ≤ d := by dsimp [n]; split <;> omega
      have hw : w.Monic := by dsimp [w]; split; exact hu.pow _; exact hv.mul (hu.pow _)
      have hwd : w.natDegree = d := by
        dsimp [w]
        split <;> rename_i hh
        · rw [hu.natDegree_pow, du]; dsimp [n]; rw [if_pos hh]; omega
        · rw [hv.natDegree_mul (hu.pow _), hu.natDegree_pow, dv, du]
          dsimp [n]; rw [if_neg hh]; omega
      let a := f.coeff d
      have hs : (f - C a * w).natDegree ≤ d - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [coeff_sub, coeff_C_mul]
        by_cases he : j = d
        · subst j; rw [← hwd, hw.coeff_natDegree]; simp [a, hwd]
        · have hgt : d < j := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hgt),
              coeff_eq_zero_of_natDegree_lt (by rwa [hwd])]
          simp
      obtain ⟨p,q,hp,hq,b,hb⟩ := ih (d-1) (by omega) _ hs
      by_cases he : d % 2 = 0
      · refine ⟨p + monomial n a, q, natDegree_add_le_of_degree_le (by omega) (le_trans (natDegree_monomial_le a) hn), by omega, b, ?_⟩
        rw [add_comp, monomial_comp]
        have hw' : w = u^n := if_pos he
        rw [hw'] at hb
        linear_combination hb
      · refine ⟨p, q + monomial n a, by omega, natDegree_add_le_of_degree_le (by omega) (le_trans (natDegree_monomial_le a) hn), b, ?_⟩
        rw [add_comp, monomial_comp]
        have hw' : w = v*u^n := if_neg he
        rw [hw'] at hb
        linear_combination hb

lemma decomp_unique (u v : Polynomial k) (du : u.natDegree = 2)
    (dv : v.natDegree = 3) (p q r s : Polynomial k)
    (H : p.comp u + v * q.comp u = r.comp u + v * s.comp u) :
    p = r ∧ q = s := by
  have H' : (p-r).comp u = -(v * (q-s).comp u) := by
    rw [sub_comp, sub_comp]
    linear_combination H
  have inj (a : Polynomial k) (h : a.comp u = 0) : a = 0 := by
    rcases comp_eq_zero_iff.mp h with h | h
    · exact h
    · have hh := congrArg natDegree h.2
      simp [du] at hh
  have hq : q = s := by
    by_contra h
    have hn : (q-s).comp u ≠ 0 := fun hz => h (sub_eq_zero.mp (inj _ hz))
    have hv' : v ≠ 0 := by intro hz; simp [hz] at dv
    have hh := congrArg natDegree H'
    rw [natDegree_neg, natDegree_mul hv' hn, natDegree_comp, natDegree_comp, du, dv] at hh
    omega
  subst s
  have hp : (p-r).comp u = 0 := by simpa using H'
  exact ⟨sub_eq_zero.mp (inj _ hp), rfl⟩

lemma seq_decomp (u v : Polynomial k) (hu : u.Monic) (hv : v.Monic)
    (du : u.natDegree = 2) (dv : v.natDegree = 3)
    (d : Nat) (f : OMA.S_mo_360061.Poly k) (hf : DegLe d f)
    (hb : ∀ (p q : Polynomial k) (b : k),
      trunc d f = p.comp u + v * q.comp u + C b * X → b = 0) :
    ∃! pq : OMA.S_mo_360061.Poly k × OMA.S_mo_360061.Poly k, DegLe d pq.1 ∧ DegLe d pq.2 ∧
      f = polyAdd (polyComp d pq.1 u.coeff) (polyMul v.coeff (polyComp d pq.2 u.coeff)) := by
  obtain ⟨p,q,hp,hq,b,h⟩ := decomp u v hu hv du dv d (trunc d f) (trunc_deg d f)
  have he : b = 0 := hb _ _ _ h
  simp [he] at h
  refine ⟨⟨p.coeff,q.coeff⟩, ⟨deg_coeff hp, deg_coeff hq, ?_⟩, ?_⟩
  · rw [seq_comp, seq_comp, trunc_inv hp, trunc_inv hq, seq_mul]
    rw [← trunc_ok hf, h]
    rfl
  · rintro ⟨r,s⟩ ⟨hr,hs,H⟩
    dsimp at hr hs H ⊢
    rw [seq_comp, seq_comp, seq_mul] at H
    have HH : (trunc d r).comp u + v * (trunc d s).comp u = p.comp u + v * q.comp u := by
      apply Polynomial.ext
      intro n
      have h1 := congrFun H n
      have h2 := congrArg (fun P : Polynomial k => P.coeff n) h
      simp [polyAdd, coeff_add, congrFun (trunc_ok hf) n] at h1 h2 ⊢
      exact h1.symm.trans h2
    obtain ⟨hh1,hh2⟩ := decomp_unique u v du dv _ _ _ _ HH
    rw [← trunc_ok hr, ← trunc_ok hs, hh1, hh2]

lemma cuspX_seq : (cuspX : OMA.S_mo_360061.Poly k) = ((X : Polynomial k)^2).coeff := by
  funext n; simp [cuspX, coeff_X_pow, eq_comm]

lemma cuspY_seq : (cuspY : OMA.S_mo_360061.Poly k) = ((X : Polynomial k)^3).coeff := by
  funext n; simp [cuspY, coeff_X_pow, eq_comm]

lemma nodeU_seq : (nodeU : OMA.S_mo_360061.Poly k) = ((X : Polynomial k)^2-X).coeff := by
  funext n; simp only [nodeU, coeff_sub, coeff_X_pow, coeff_X]
  split <;> split <;> simp_all <;> omega

lemma nodeV_seq : (nodeV : OMA.S_mo_360061.Poly k) = ((X : Polynomial k)^3-X^2).coeff := by
  funext n; simp only [nodeV, coeff_sub, coeff_X_pow]
  by_cases h3 : n = 3 <;> by_cases h2 : n = 2 <;> simp_all [eq_comm]

lemma part3 : Part3 := by
  intro k _
  refine ⟨?_, by intro t; ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf h1
    refine ⟨⟨f 0, f 2, f 3⟩, ?_, ?_⟩
    · funext n
      by_cases hn : n ≤ 3
      · interval_cases n <;> simp [polyAdd, polyConst, polySmul, cuspX, cuspY, InCuspRing] at h1 ⊢ <;> assumption
      · simp [polyAdd, polyConst, polySmul, cuspX, cuspY, hf n (by omega),
          show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · rintro ⟨a,b,c⟩ H
      have h0 := congrFun H 0
      have h2 := congrFun H 2
      have h3 := congrFun H 3
      simp [polyAdd, polyConst, polySmul, cuspX, cuspY] at h0 h2 h3
      simp [h0,h2,h3]
  · intro x y h2 h3
    by_cases hy : y = 0
    · subst y; simpa using h2
    · have hh : (x-y)*y^2 = 0 := by linear_combination h3 - x*h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hy))
  · rintro t ht ⟨h2,h3⟩
    have hh2 := (mul_eq_zero.mp h2).resolve_right ht
    have hh3 := (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ ht)
    have hh : (1 : k) = 0 := by linear_combination hh3 - hh2
    exact one_ne_zero hh
  · rw [cuspX_seq, cuspY_seq, seq_mul, seq_pow]
    congr 1
    ring
  · intro d f hf hc
    change f 1 = 0 at hc
    rw [cuspX_seq, cuspY_seq]
    apply seq_decomp _ _ (monic_X_pow 2) (monic_X_pow 3) (natDegree_X_pow 2) (natDegree_X_pow 3) d f hf
    intro p q b hb
    have hleft : (trunc d f).derivative.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      norm_num [congrFun (trunc_ok hf) 1, hc]
    have hh := congrArg (fun P : Polynomial k => P.derivative.eval 0) hb
    simp [hleft, derivative_add, derivative_mul, derivative_comp, derivative_X_pow,
      eval_add, eval_mul, eval_pow, eval_X, coeff_derivative,
      congrFun (trunc_ok hf) 1, hc] at hh
    exact hh.symm
  · rintro g h ⟨g0,g1⟩ ⟨h0,h1⟩
    norm_num [polyMul, finSum, g0,g1,h0,h1]
  · intro a b c
    let f : OMA.S_mo_360061.Poly k := fun n => if n = 0 then a else if n = 2 then b else if n = 3 then c else 0
    refine ⟨f, ⟨?_, by simp [InCuspRing,f], by simp [f], by simp [f], by simp [f]⟩, ?_⟩
    · intro n hn
      simp [f, show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · rintro g ⟨hd,h1,h0,h2,h3⟩
      funext n
      by_cases hn : n ≤ 3
      · interval_cases n <;> simp_all [f, InCuspRing]
      · simp [f, hd n (by omega), show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]

lemma part4 : Part4 := by
  intro k _
  refine ⟨?_, by intro t; dsimp; ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f ⟨hf,he⟩
    have hsum : f 1 + f 2 + f 3 = 0 := by
      norm_num [polyEval, finSum] at he
      linear_combination he.symm
    refine ⟨⟨f 0,-f 1,f 3⟩, ?_, ?_⟩
    · funext n
      by_cases hn : n ≤ 3
      · interval_cases n <;> simp [polyAdd, polyConst, polySmul, nodeU, nodeV] <;> linear_combination hsum
      · simp [polyAdd, polyConst, polySmul, nodeU, nodeV, hf n (by omega),
          show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · rintro ⟨a,b,c⟩ H
      have h0 := congrFun H 0
      have h1 := congrFun H 1
      have h3 := congrFun H 3
      simp [polyAdd, polyConst, polySmul, nodeU, nodeV] at h0 h1 h3
      simp [h0,h3,show -f 1 = b by rw [h1]; ring]
  · intro x y
    constructor
    · rintro ⟨h1,h2⟩
      have H : (x-y)*(y^2-y) = 0 := by linear_combination h2 - x*h1
      rcases mul_eq_zero.mp H with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · have hy : y = 0 ∨ y = 1 := by
          have h' : y*(y-1) = 0 := by linear_combination h
          simpa [sub_eq_zero] using mul_eq_zero.mp h'
        have hx : x = 0 ∨ x = 1 := by
          have h' : x*(x-1) = 0 := by linear_combination h1+h
          simpa [sub_eq_zero] using mul_eq_zero.mp h'
        exact Or.inr ⟨hx,hy⟩
    · rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩) <;> simp
  · rintro t ht _ ⟨h1,h2⟩
    have H : t*t = 0 := by linear_combination -(h2) + (2*t)*h1
    exact ht ((mul_eq_zero.mp H).elim id id)
  · rw [nodeU_seq, nodeV_seq, seq_mul, seq_mul, seq_pow]
    funext n
    rw [polyAdd, ← coeff_add]
    congr 1
    ring
  · rintro d f ⟨hf,he⟩
    rw [nodeU_seq, nodeV_seq]
    let u : Polynomial k := X^2-X
    let v : Polynomial k := X^3-X^2
    have du : u.natDegree = 2 := by
      dsimp [u]; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    have dv : v.natDegree = 3 := by
      dsimp [v]; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    have hu : u.Monic := monic_of_natDegree_le_of_coeff_eq_one 2 (by omega) (by simp [u, coeff_X])
    have hv : v.Monic := monic_of_natDegree_le_of_coeff_eq_one 3 (by omega) (by simp [v, coeff_X_pow])
    apply seq_decomp u v hu hv du dv d f hf
    intro p q b hb
    rw [← trunc_ok hf, seq_eval (trunc_deg d f), seq_eval (trunc_deg d f)] at he
    rw [hb] at he
    simpa [u,v,eval_add,eval_comp,eval_mul,eval_pow,eval_sub] using he.symm
  · rintro d e g h ⟨hg,g0,g1⟩ ⟨hh,h0,h1⟩
    rw [← trunc_ok hg, ← trunc_ok hh]
    let G := trunc d g
    let H := trunc e h
    have Hd : (G*H).natDegree ≤ d+e := natDegree_mul_le_of_le (trunc_deg d g) (trunc_deg e h)
    have Hdd : (G*H).derivative.natDegree ≤ d+e := le_trans (natDegree_derivative_le _) (by omega)
    have g0' : G.eval 0 = 0 := by rw [← seq_eval (trunc_deg d g), trunc_ok hg]; exact g0
    have g1' : G.eval 1 = 0 := by rw [← seq_eval (trunc_deg d g), trunc_ok hg]; exact g1
    have h0' : H.eval 0 = 0 := by rw [← seq_eval (trunc_deg e h), trunc_ok hh]; exact h0
    have h1' : H.eval 1 = 0 := by rw [← seq_eval (trunc_deg e h), trunc_ok hh]; exact h1
    rw [seq_mul, seq_deriv, seq_eval Hd, seq_eval Hdd, seq_eval Hdd]
    simp [derivative_mul, eval_add, eval_mul, g0', g1', h0', h1']
  · intro a b c
    let f : OMA.S_mo_360061.Poly k := fun n => if n = 0 then a else if n = 1 then b else if n = 2 then -c-2*b else if n = 3 then c+b else 0
    refine ⟨f, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro n hn
      simp [f, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · norm_num [polyEval, finSum, f] <;> ring
    · norm_num [polyEval, finSum, f]
    · norm_num [polyEval, polyDeriv, finSum, f]
    · norm_num [polyEval, polyDeriv, finSum, f] <;> ring
    · rintro g ⟨⟨hd,he⟩,h0,h1,h2⟩
      have h4 := hd 4 (by omega)
      norm_num [polyEval, polyDeriv, finSum, h4] at he h0 h1 h2
      funext n
      by_cases hn : n ≤ 3
      · interval_cases n <;> simp [f] <;> first | assumption | linear_combination -h2 - 3*he - 2*h1 | linear_combination h2 + 2*he + h1
      · simp [f, hd n (by omega), show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]

end OMA.P_mo_360061

theorem OMA.solution : type_of% @OMA.S_mo_360061.main :=
  ⟨OMA.P_mo_360061.part1, OMA.P_mo_360061.part2, OMA.P_mo_360061.part3, OMA.P_mo_360061.part4⟩
