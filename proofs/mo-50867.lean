import OMAStatements.S_mo_50867
import Mathlib

open OMA.S_mo_50867

namespace OMA.P_mo_50867

abbrev ringOf {R : Type} {a m : R → R → R} {n : R → R} {z o : R}
    (h : IsCommRing R a m n z o) : CommRing R :=
  letI : Add R := ⟨a⟩
  letI : Mul R := ⟨m⟩
  letI : Neg R := ⟨n⟩
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

theorem obstruction {R V : Type}
    (a m : R → R → R) (n : R → R) (z o q : R)
    (vz : V) (va : V → V → V) (vn : V → V) (s : R → V → V)
    (g : (Nat → V) → (Nat → V) → (Nat → V)) (u : Nat → V) (c : (Nat → V) → R)
    (hd : IsIntegralDomain R a m n z o) (hq : q ≠ o)
    (hg : IsConnectedGradedDomain a m n z o vz va vn s g u c)
    (A B C D : Nat → V)
    (hA : HasFiniteSupport vz A) (hB : HasFiniteSupport vz B)
    (hC : HasFiniteSupport vz C) (hD : HasFiniteSupport vz D)
    (hab : ∀ i, g A B i = s q (g B A i)) (hac : ∀ i, g A C i = s q (g C A i))
    (hbd : ∀ i, g B D i = s q (g D B i)) (hcd : ∀ i, g C D i = s q (g D C i))
    (hdet : ∀ i, va (g A D i) (vn (s q (g B C i))) = u i) :
    (∀ i, 1 ≤ i → A i = vz ∧ B i = vz ∧ C i = vz ∧ D i = vz) ∧
      (((∀ i, B i = vz) ∧ (∀ i, C i = vz) ∧ m (c A) (c D) = o) ∨
       ((∀ i, A i = vz) ∧ (∀ i, D i = vz) ∧ n (m q (m (c B) (c C))) = o)) := by
  classical
  letI := ringOf hd.1
  letI : Add V := ⟨va⟩
  letI : Neg V := ⟨vn⟩
  letI : Zero V := ⟨vz⟩
  letI := AddGroup.ofLeftAxioms hg.2.2.1 hg.1 hg.2.1
  rcases hg with ⟨_, _, _, hsadd, hsmul, hsone, hsneg, hstors, hcu, hu, hc0,
    hcg, hcs, hca, hcn, hgl, hgr, hgzr, hgzl, htop⟩
  have szero (r : R) : s r vz = vz := by
    have h (v : V) : s z v = vz := by
      have he := hsadd z z v
      rw [hd.1.2.2.1] at he
      exact add_left_cancel (show s z v + (0 : V) = s z v + s z v from
        (add_zero _).trans he) |>.symm
    calc
      s r vz = s r (s z vz) := congrArg (s r) (h vz).symm
      _ = s (m r z) vz := (hsmul r z vz).symm
      _ = s z vz := congrArg (fun k => s k vz) (show r * (0 : R) = 0 from mul_zero r)
      _ = vz := h vz
  have kill (X Y : Nat → V) (hx : c X ≠ z)
      (he : ∀ i, g X Y i = s q (g Y X i) ∨ g Y X i = s q (g X Y i)) :
      ∀ i, Y i = vz := by
    by_contra hn
    push_neg at hn
    let i := Nat.find hn
    have hlow (k : Nat) (hk : k < i) : Y k = vz := by
      by_contra h
      exact Nat.find_min hn hk h
    have e := he i
    rw [hgl X Y i hlow, hgr X Y i hlow, ← hsmul] at e
    have hdiff : s (a (c X) (n (m q (c X)))) (Y i) = vz := by
      rw [hsadd, hsneg, ← e.elim id id]
      exact add_neg_cancel _
    have hz := (hstors _ _ hdiff).resolve_right (Nat.find_spec hn)
    have heq : c X - q * c X = 0 := hz
    have hp : (1 - q) * c X = 0 := by
      linear_combination heq
    have h1 := (hd.2.2 _ _ hp).resolve_right hx
    exact hq (sub_eq_zero.mp h1).symm
  have topZero (X Y : Nat → V) (hx : c X ≠ z) (hy : c Y ≠ z)
      (fx : HasFiniteSupport vz X) (fy : HasFiniteSupport vz Y)
      (h : ∀ i, 1 ≤ i → g X Y i = vz) :
      ∀ i, 1 ≤ i → X i = vz ∧ Y i = vz := by
    obtain ⟨nx, hnx⟩ := fx
    obtain ⟨ny, hny⟩ := fy
    let dx := Nat.findGreatest (fun i => X i ≠ vz) nx
    let dy := Nat.findGreatest (fun i => Y i ≠ vz) ny
    have tx k (hk : dx < k) : X k = vz := by
      by_cases hb : k ≤ nx
      · exact not_not.mp (Nat.findGreatest_is_greatest hk hb)
      · exact hnx k (by omega)
    have ty k (hk : dy < k) : Y k = vz := by
      by_cases hb : k ≤ ny
      · exact not_not.mp (Nat.findGreatest_is_greatest hk hb)
      · exact hny k (by omega)
    have px : X dx ≠ vz := by
      by_cases hd0 : dx = 0
      · rw [hd0]
        exact fun hz => hx ((hc0 X).mpr hz)
      · exact Nat.findGreatest_of_ne_zero rfl hd0
    have py : Y dy ≠ vz := by
      by_cases hd0 : dy = 0
      · rw [hd0]
        exact fun hz => hy ((hc0 Y).mpr hz)
      · exact Nat.findGreatest_of_ne_zero rfl hd0
    have h0 : dx + dy = 0 := by
      by_contra hh
      exact htop X Y dx dy px tx py ty (h _ (by omega))
    exact fun i hi => ⟨tx i (by omega), ty i (by omega)⟩
  have hd0 := congrArg c (funext hdet)
  rw [hca, hcg, hcn, hcs, hcg, hcu] at hd0
  change c A * c D + -(q * (c B * c C)) = 1 at hd0
  by_cases had : c A * c D = 0
  · have hbcd : -(q * (c B * c C)) = 1 := by simpa [had] using hd0
    have hbq : q * (c B * c C) ≠ 0 := by
      intro hh
      exact hd.2.1 (hbcd.symm.trans (show -(q * (c B * c C)) = (0 : R) by rw [hh, neg_zero]))
    have hq0 : q ≠ z := fun h => hbq (by change q = 0 at h; rw [h, zero_mul])
    have hb0 : c B ≠ z := fun h => hbq (by change c B = 0 at h; rw [h, zero_mul, mul_zero])
    have hc0' : c C ≠ z := fun h => hbq (by change c C = 0 at h; rw [h, mul_zero, mul_zero])
    have za := kill B A hb0 (fun i => Or.inr (hab i))
    have zd := kill B D hb0 (fun i => Or.inl (hbd i))
    have zz i (hi : 1 ≤ i) : g B C i = vz := by
      have e := hdet i
      rw [hgzl _ _ za, hu i hi] at e
      change (0 : V) + -(s q (g B C i)) = 0 at e
      rw [zero_add, neg_eq_zero] at e
      exact (hstors _ _ e).resolve_left hq0
    exact ⟨fun i hi => ⟨za i, (topZero B C hb0 hc0' hB hC zz i hi).1,
      (topZero B C hb0 hc0' hB hC zz i hi).2, zd i⟩, Or.inr ⟨za, zd, hbcd⟩⟩
  · have ha0 : c A ≠ z := fun h => had (by change c A = 0 at h; rw [h, zero_mul])
    have hd0' : c D ≠ z := fun h => had (by change c D = 0 at h; rw [h, mul_zero])
    have zb := kill A B ha0 (fun i => Or.inl (hab i))
    have zc := kill A C ha0 (fun i => Or.inl (hac i))
    have eqAD i : g A D i = u i := by
      have e := hdet i
      rw [hgzl _ _ zb, szero] at e
      change g A D i + -(0 : V) = u i at e
      simpa using e
    have ht := topZero A D ha0 hd0' hA hD (fun i hi => (eqAD i).trans (hu i hi))
    have he := congrArg c (funext eqAD)
    rw [hcg, hcu] at he
    exact ⟨fun i hi => ⟨(ht i hi).1, zb i, zc i, (ht i hi).2⟩, Or.inl ⟨zb, zc, he⟩⟩

theorem oneLeft (p : Nat → Int) (i : Nat) : polyMul polyOne p i = p i := by
  have h (k : Nat) : polyMulAux polyOne p i k = p i := by
    induction k with
    | zero => simp [polyMulAux, polyOne]
    | succ k ih => simp [polyMulAux, polyOne, ih]
  exact h i

theorem bOne (i : Nat) : polyMul polyB polyOne i = polyB i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      have h (k : Nat) : polyMulAux polyB polyOne (i + 2) (k + 1) = 0 := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [polyMulAux, ih]
          change (0 : Int) + 0 * _ = 0
          simp
      exact h (i + 1)

theorem zeroProd (p : Nat → Int) (i : Nat) :
    polyMul polyZero p i = 0 ∧ polyMul p polyZero i = 0 := by
  have h (k : Nat) : polyMulAux polyZero p i k = 0 ∧ polyMulAux p polyZero i k = 0 := by
    induction k with
    | zero => simp [polyMulAux, polyZero]
    | succ k ih => simp [polyMulAux, polyZero, ih.1, ih.2]
  exact h i

set_option maxHeartbeats 2000000 in
theorem determinant {R : Type} [CommRing R] (q qi : R) (hqi : qi * q = 1)
    (i j : Fin 10) :
    delta2 (· + ·) (· * ·) Neg.neg 0 1 q qi (det2Vec Neg.neg 0 1 q) i j =
      det2Vec Neg.neg 0 1 q i * det2Vec Neg.neg 0 1 q j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [delta2, det2Vec, rsub, Fin.ofNat, hqi] <;>
    first | rfl | linear_combination -hqi | ring

end OMA.P_mo_50867

open OMA.P_mo_50867

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_50867.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V a m n z o q vz va vn s g u c hd _ _ hq hg
    exact obstruction a m n z o q vz va vn s g u c hd hq hg
  · refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
    · intro i
      simp [oneLeft, bOne]
    · intro i
      simp [(zeroProd polyOne i).1, (zeroProd polyOne i).2]
    · intro i
      simp [oneLeft, bOne]
    · intro i
      simp [(zeroProd polyOne i).1, (zeroProd polyOne i).2]
    · intro i
      simp [oneLeft, (zeroProd polyB i).2]
  · refine ⟨?_, ?_, ?_⟩
    · rintro k ⟨i, j, l, m⟩ (h | h) <;>
        simp_all [pbwCombine, pbwSplit, Nat.min_def] <;> omega
    · rintro ⟨i, j, k, l⟩
      simp [pbwCombine, pbwSplit, Nat.min_def]
      split <;> simp_all <;> omega
    · intro R a m n z o q qi h
      exact h
  · refine ⟨?_, ?_⟩
    · intro R a m n z o q qi hr hqi
      letI := ringOf hr
      change q * qi = 1 at hqi
      have hqi' : qi * q = 1 := by rwa [mul_comm]
      have hgroup := determinant q qi hqi'
      refine ⟨⟨hgroup, ?_⟩, ?_, ?_, ?_⟩
      · change (0 : R) + 1 + 0 = 1
        simp
      · intro v hv
        change v 3 - q * v 5 = 0 at hv
        have h3 : v 3 = q * v 5 := sub_eq_zero.mp hv
        constructor <;> intro i <;> fin_cases i <;>
          first
          | change (0 : R) - q * 0 = 0
            simp
          | exact hv
          | change v 2 - q * (qi * v 2) = 0
            linear_combination -v 2 * hqi
          | change v 6 - q * (qi * v 6) = 0
            linear_combination -v 6 * hqi
          | change v 1 - q * (qi * v 1) = 0
            linear_combination -v 1 * hqi
          | change v 8 - q * (qi * v 8) = 0
            linear_combination -v 8 * hqi
          | change v 5 - q * (v 3 + (qi - q) * v 5) = 0
            rw [h3]
            linear_combination -v 5 * hqi
      · intro inv hi
        change inv * (1 + q * q) = 1 at hi
        constructor
        · intro v
          let lam := inv * (v 3 - q * v 5)
          constructor
          · change v 3 - lam * 1 - q * (v 5 - lam * -q) = 0
            dsimp [lam]
            linear_combination -(v 3 - q * v 5) * hi
          · intro i
            change v i - lam * det2Vec n z o q i + lam * det2Vec n z o q i = v i
            exact sub_add_cancel _ _
        · change (inv * q - q * inv = 0) ∧ (- (inv * q) + (0 + inv * q + 0) = 0) ∧
            (- (inv * q) + inv * q = 0) ∧ (q * (inv * q) + inv = 1)
          refine ⟨by ring, by simp, by simp, ?_⟩
          linear_combination hi
      · intro ht hn ⟨ψ, hadd, hsmul, hdet, hker⟩
        change 1 + q * q = 0 at ht
        let e : Fin 10 → R := basis10 z o 3
        let f : Fin 10 → R := basis10 z o 5
        let d : Fin 10 → R := det2Vec n z o q
        have hadd' (v w : Fin 10 → R) : ψ (fun i => v i + w i) = ψ v + ψ w := hadd v w
        have hs (r : R) (v : Fin 10 → R) : ψ (fun i => r * v i) = r * ψ v := hsmul r v
        have hd : ψ d = 1 := hdet
        let t := ψ e
        let w : Fin 10 → R := fun i => e i + (-t) * d i
        have hw : ψ w = 0 := by
          change ψ (fun i => e i + (-t) * d i) = 0
          rw [hadd', hs, hd, mul_one]
          exact add_neg_cancel t
        have hh := hker w hw 5
        have hrow (v : Fin 10 → R) (j : Fin 10) :
            delta2 a m n z o q qi v 5 j =
              if j = 2 then qi * v 2 else if j = 3 then v 5 else
              if j = 5 then v 3 + (qi - q) * v 5 else if j = 6 then qi * v 6 else 0 := by
          fin_cases j <;> rfl
        have hvec : (fun j => delta2 a m n z o q qi w 5 j) =
            fun j => f j + (q * t) * d j := by
          funext j
          rw [hrow]
          fin_cases j <;>
            first
            | change (0 : R) = 0 + (q * t) * 0
              simp
            | change qi * (0 + (-t) * 0) = 0 + (q * t) * 0
              simp
            | change 0 + (-t) * (-q) = 0 + (q * t) * 1
              ring
            | change 1 + (-t) * 1 + (qi - q) * (0 + (-t) * (-q)) = 1 + (q * t) * (-q)
              linear_combination t * hqi'
        rw [hvec, hadd', hs, hd, mul_one] at hh
        change ψ f + q * t = 0 at hh
        have hvec' : d = fun j => e j + (-q) * f j := by
          funext j
          fin_cases j <;>
            first
            | change (0 : R) = 0 + (-q) * 0
              simp
            | change (1 : R) = 1 + (-q) * 0
              simp
            | change -q = 0 + (-q) * 1
              simp
        rw [hvec', hadd', hs] at hd
        apply hn
        change (1 : R) = 0
        linear_combination -hd - q * hh + t * ht
    · intro i
      induction i using Nat.twoStepInduction with
      | zero => decide
      | one => decide
      | more i ih _ =>
        rw [peterWeylDimSum]
        linear_combination ih
