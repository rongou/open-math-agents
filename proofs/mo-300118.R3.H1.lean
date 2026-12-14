import OMAReductions.R_mo_300118_R3

/-!
# Proof of H1 for MathOverflow 300118 (Reduction R3)

Credit: @bigdegenenergy
-/

namespace OMA.P_mo_300118_R3_H1

open OMA.S_mo_300118

private lemma affine_conj {a b u v x : ℕ} (ha : 1 ≤ a) (hcenter : v * b = u * (a - 1)) :
    v * (a * x + b) + u = a * (v * x + u) := by
  calc
    v * (a * x + b) + u
        = a * (v * x) + (v * b + u) := by ring
    _ = a * (v * x) + (u * (a - 1) + u) := by rw [hcenter]
    _ = a * (v * x) + u * ((a - 1) + 1) := by ring
    _ = a * (v * x) + u * a := by rw [Nat.sub_add_cancel ha]
    _ = a * (v * x + u) := by ring

private lemma moat_modulus_props {d u v R j : ℕ} (hd : 2 ≤ d) (hu : 0 < u) (hv : 0 < v)
    (hdu : d.Coprime u) (hdv : d.Coprime v) (hR : 2 * v + u ≤ R) (hj : 1 ≤ j) :
    let A := d ^ j * R - u
    let g := A.gcd v
    let p := (A / g).minFac
    p.Prime ∧ 0 < g ∧ p.Coprime (v / g) ∧ d.Coprime (p * g) ∧ p * g ∣ A ∧ u ≤ d ^ j * R := by
  intro A g p
  have hdj : 2 ≤ d ^ j := by
    calc
      2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ j := Nat.pow_le_pow_right (by omega) hj
  have hR_lt : v + u < d ^ j * R := by nlinarith
  have hu_le : u ≤ d ^ j * R := by omega
  have hvA : v < A := by dsimp [A]; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A hv
  have hBg : (A / g) * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A v)
  have hWg : (v / g) * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_right A v)
  have hBW : (A / g).Coprime (v / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hW_pos : 0 < v / g := Nat.pos_of_mul_pos_right (hWg.symm ▸ hv)
  have hWB : v / g < A / g := by
    by_contra! hle
    have := Nat.mul_le_mul_right g hle
    omega
  have hB2 : 2 ≤ A / g := by omega
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_B : p ∣ A / g := Nat.minFac_dvd (A / g)
  have hp_cop_W : p.Coprime (v / g) := hBW.coprime_dvd_left hp_dvd_B
  have hpg_dvd_A : p * g ∣ A := by
    calc
      p * g ∣ (A / g) * g := Nat.mul_dvd_mul_right hp_dvd_B g
      _ = A := hBg
  have hp_dvd_A : p ∣ A := dvd_trans (dvd_mul_right p g) hpg_dvd_A
  have hp_ndvd_d : ¬ (p ∣ d) := by
    intro hpd
    have hpdj : p ∣ d ^ j := dvd_pow hpd (by omega)
    have hpdjR : p ∣ d ^ j * R := dvd_mul_of_dvd_left hpdj R
    have hA_add : A + u = d ^ j * R := Nat.sub_add_cancel hu_le
    rw [← hA_add] at hpdjR
    have hpu : p ∣ u := (Nat.dvd_add_right hp_dvd_A).mp hpdjR
    have hp1 : p ∣ 1 := by
      rw [← hdu.gcd_eq_one]
      exact Nat.dvd_gcd hpd hpu
    exact hp_prime.ne_one (Nat.dvd_one.mp hp1)
  have hdp : d.Coprime p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_d).symm
  have hdg : d.Coprime g := hdv.coprime_dvd_right (Nat.gcd_dvd_right A v)
  have hdpg : d.Coprime (p * g) := hdp.mul_right hdg
  exact ⟨hp_prime, hg_pos, hp_cop_W, hdpg, hpg_dvd_A, hu_le⟩

end OMA.P_mo_300118_R3_H1

theorem OMA.solution : OMA.R_mo_300118_R3.H1 := by
  classical
  intro S hS_ne hS ⟨d, u, v, hd2, hu_pos, hv_pos, _, hdu, hdv, hrel⟩ p
  let P_min : ℕ → Prop := fun n =>
    ∃ q : {q : ℕ // q.Prime}, (OMA.S_mo_300118.affineGraph S).Reachable p q ∧ q.1 = n
  have hex_min : ∃ n, P_min n := ⟨p.1, p, SimpleGraph.Reachable.refl p, rfl⟩
  let r_val := Nat.find hex_min
  obtain ⟨r, hr_reach, hr_eq⟩ := Nat.find_spec hex_min
  have hr_le : ∀ q : {q : ℕ // q.Prime},
      (OMA.S_mo_300118.affineGraph S).Reachable p q → r.1 ≤ q.1 := by
    intro q hq
    rw [hr_eq]
    exact Nat.find_min' hex_min ⟨q, hq, rfl⟩
  have hpow_rel : ∀ q : {q : ℕ // q.Prime},
      (OMA.S_mo_300118.affineGraph S).Reachable r q →
      ∃ n : ℕ, v * q.1 + u = d ^ n * (v * r.1 + u) := by
    intro q hrq
    have hpre : ∃ a b : ℕ, d ^ a * (v * q.1 + u) = d ^ b * (v * r.1 + u) := by
      have hpath := ((OMA.S_mo_300118.affineGraph S).reachable_iff_reflTransGen r q).mp hrq
      clear hrq
      induction hpath with
      | refl => exact ⟨0, 0, rfl⟩
      | @tail x y _ hadj ih =>
        obtain ⟨a, b, hab⟩ := ih
        rcases hadj.2 with ⟨ab, hmem, heq⟩ | ⟨ab, hmem, heq⟩
        · obtain ⟨hcenter, m, _, ha_eq⟩ := hrel ab hmem
          have hconj : v * y.1 + u = d ^ m * (v * x.1 + u) := by
            rw [← heq, ← ha_eq]
            exact OMA.P_mo_300118_R3_H1.affine_conj (hS ab hmem).1.le hcenter
          refine ⟨a, m + b, ?_⟩
          calc
            d ^ a * (v * y.1 + u)
                = d ^ a * (d ^ m * (v * x.1 + u)) := by rw [hconj]
            _ = d ^ m * (d ^ a * (v * x.1 + u)) := by ring
            _ = d ^ m * (d ^ b * (v * r.1 + u)) := by rw [hab]
            _ = d ^ (m + b) * (v * r.1 + u) := by rw [pow_add]; ring
        · obtain ⟨hcenter, m, _, ha_eq⟩ := hrel ab hmem
          have hconj : v * x.1 + u = d ^ m * (v * y.1 + u) := by
            rw [← heq, ← ha_eq]
            exact OMA.P_mo_300118_R3_H1.affine_conj (hS ab hmem).1.le hcenter
          refine ⟨a + m, b, ?_⟩
          calc
            d ^ (a + m) * (v * y.1 + u)
                = d ^ a * (d ^ m * (v * y.1 + u)) := by rw [pow_add]; ring
            _ = d ^ a * (v * x.1 + u) := by rw [hconj]
            _ = d ^ b * (v * r.1 + u) := hab
    obtain ⟨a, b, hab⟩ := hpre
    have hqr : r.1 ≤ q.1 := hr_le q (hr_reach.trans hrq)
    have hle : a ≤ b := by
      by_contra! hlt
      have hda : d ^ a = d ^ b * d ^ (a - b) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hda, mul_assoc] at hab
      have hdb_pos : 0 < d ^ b := pow_pos (by omega) b
      have heq' : d ^ (a - b) * (v * q.1 + u) = v * r.1 + u :=
        Nat.eq_of_mul_eq_mul_left hdb_pos hab
      have hdab : 2 ≤ d ^ (a - b) := by
        calc
          2 ≤ d := hd2
          _ = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ (a - b) := Nat.pow_le_pow_right (by omega) (by omega)
      have hvu_pos : 0 < v * q.1 + u := by positivity
      have hlt' : v * q.1 + u < v * r.1 + u := by nlinarith
      have hq_lt_r : q.1 < r.1 := by nlinarith
      omega
    refine ⟨b - a, ?_⟩
    have hdb : d ^ b = d ^ a * d ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hdb, mul_assoc] at hab
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) a) hab
  let R := v * r.1 + u
  have hR_lb : 2 * v + u ≤ R := by
    have hr2 : 2 ≤ r.1 := r.2.two_le
    dsimp [R]
    nlinarith
  have hR_pos : 0 < R := by positivity
  let M := S.sup Prod.fst
  have hstep_exp : ∀ {x y : {q : ℕ // q.Prime}} {nx ny : ℕ},
      (OMA.S_mo_300118.affineGraph S).Adj x y →
      v * x.1 + u = d ^ nx * R → v * y.1 + u = d ^ ny * R → ny ≤ nx + M := by
    intro x y nx ny hadj hx hy
    have hpow_inj : Function.Injective (fun n => d ^ n) :=
      Nat.pow_right_injective hd2
    rcases hadj.2 with ⟨ab, hmem, heq⟩ | ⟨ab, hmem, heq⟩
    · obtain ⟨hcenter, m, hm1, ha_eq⟩ := hrel ab hmem
      have hconj : v * y.1 + u = d ^ m * (v * x.1 + u) := by
        rw [← heq, ← ha_eq]
        exact OMA.P_mo_300118_R3_H1.affine_conj (hS ab hmem).1.le hcenter
      rw [hx, hy] at hconj
      have hpow_eq : d ^ ny = d ^ (m + nx) := by
        apply Nat.eq_of_mul_eq_mul_right hR_pos
        calc
          d ^ ny * R = d ^ m * (d ^ nx * R) := hconj
          _ = d ^ (m + nx) * R := by rw [pow_add]; ring
      have hny : ny = m + nx := hpow_inj hpow_eq
      have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
      have hm_le_ab : m ≤ ab.1 := le_of_lt <| by
        calc
          m < 2 ^ m := hm2
          _ ≤ d ^ m := Nat.pow_le_pow_left hd2 m
          _ = ab.1 := ha_eq.symm
      have hab_le_M : ab.1 ≤ M := Finset.le_sup (f := Prod.fst) hmem
      omega
    · obtain ⟨hcenter, m, _, ha_eq⟩ := hrel ab hmem
      have hconj : v * x.1 + u = d ^ m * (v * y.1 + u) := by
        rw [← heq, ← ha_eq]
        exact OMA.P_mo_300118_R3_H1.affine_conj (hS ab hmem).1.le hcenter
      rw [hx, hy] at hconj
      have hpow_eq : d ^ nx = d ^ (m + ny) := by
        apply Nat.eq_of_mul_eq_mul_right hR_pos
        calc
          d ^ nx * R = d ^ m * (d ^ ny * R) := hconj
          _ = d ^ (m + ny) * R := by rw [pow_add]; ring
      have hnx : nx = m + ny := hpow_inj hpow_eq
      omega
  let A (j : ℕ) := d ^ j * R - u
  let g (j : ℕ) := (A j).gcd v
  let p_j (j : ℕ) := (A j / g j).minFac
  let m_j (j : ℕ) := p_j j * g j
  let L := ∏ j ∈ Finset.Icc 1 M, (m_j j).totient
  let P := (Finset.Icc 1 M).sup p_j
  let K := (v * P + u + 1) * L
  have hprops : ∀ j ∈ Finset.Icc 1 M,
      (p_j j).Prime ∧ 0 < g j ∧ (p_j j).Coprime (v / g j) ∧
        d.Coprime (m_j j) ∧ m_j j ∣ A j ∧ u ≤ d ^ j * R := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact OMA.P_mo_300118_R3_H1.moat_modulus_props hd2 hu_pos hv_pos hdu hdv hR_lb hj1
  have hL_pos : 0 < L := by
    apply Finset.prod_pos
    intro j hj
    obtain ⟨hp_pr, hg_pos, _⟩ := hprops j hj
    exact Nat.totient_pos.mpr (Nat.mul_pos hp_pr.pos hg_pos)
  have hmoat : ∀ j ∈ Finset.Icc 1 M,
      ¬ ∃ q : {q : ℕ // q.Prime}, v * q.1 + u = d ^ (K + j) * R := by
    intro j hj ⟨q, hq⟩
    obtain ⟨hp_pr, hg_pos, hpW, hdm, hmA, hu_le⟩ := hprops j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have htot_dvd : (m_j j).totient ∣ K :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
    rcases htot_dvd with ⟨c, hc⟩
    have hd_tot : d ^ (m_j j).totient ≡ 1 [MOD m_j j] := Nat.ModEq.pow_totient hdm
    have hdK : d ^ K ≡ 1 [MOD m_j j] := by
      rw [hc, pow_mul]
      simpa using hd_tot.pow c
    have hdKj : d ^ (K + j) * R ≡ d ^ j * R [MOD m_j j] := by
      rw [pow_add, mul_assoc]
      simpa using hdK.mul_right (d ^ j * R)
    have hAu : u ≡ d ^ j * R [MOD m_j j] := by
      apply Nat.modEq_of_dvd' hu_le
      exact hmA
    have hu_mod : u ≡ d ^ (K + j) * R [MOD m_j j] := hAu.trans hdKj.symm
    have hm_dvd_sub : m_j j ∣ d ^ (K + j) * R - u := hu_mod.dvd'
    have hsub_eq : d ^ (K + j) * R - u = v * q.1 := by omega
    rw [hsub_eq] at hm_dvd_sub
    have hWg : (v / g j) * g j = v := Nat.div_mul_cancel (Nat.gcd_dvd_right (A j) v)
    have hp_dvd_Wq : p_j j ∣ (v / g j) * q.1 := by
      apply Nat.dvd_of_mul_dvd_mul_right hg_pos
      calc
        p_j j * g j = m_j j := rfl
        _ ∣ v * q.1 := hm_dvd_sub
        _ = ((v / g j) * g j) * q.1 := by rw [hWg]
        _ = ((v / g j) * q.1) * g j := by ring
    have hp_dvd_q : p_j j ∣ q.1 := hpW.dvd_of_dvd_mul_left hp_dvd_Wq
    have hK_lb : v * P + u + 1 ≤ K := Nat.le_mul_of_pos_right _ hL_pos
    have hP_lt_dK : v * P + u < d ^ K * R := by
      calc
        v * P + u < 2 ^ (v * P + u) := Nat.lt_two_pow_self
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ d ^ K := Nat.pow_le_pow_left hd2 K
        _ ≤ d ^ K * R := Nat.le_mul_of_pos_right _ hR_pos
    have hdK_le : d ^ K * R ≤ d ^ (K + j) * R :=
      Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega) (by omega))
    have hP_lt_q : P < q.1 := by
      have : v * P + u < v * q.1 + u := by omega
      nlinarith
    have hp_le_P : p_j j ≤ P := Finset.le_sup hj
    have hp_lt_q : p_j j < q.1 := lt_of_le_of_lt hp_le_P hP_lt_q
    rcases (Nat.dvd_prime q.2).mp hp_dvd_q with h1 | heq
    · exact hp_pr.ne_one h1
    · exact hp_lt_q.ne heq
  have hbound : ∀ q : {q : ℕ // q.Prime},
      (OMA.S_mo_300118.affineGraph S).Reachable p q → q.1 ≤ d ^ K * R := by
    intro q hq
    have hrq : (OMA.S_mo_300118.affineGraph S).Reachable r q := hr_reach.symm.trans hq
    obtain ⟨nq, hnq⟩ := hpow_rel q hrq
    have hnq_le : nq ≤ K := by
      have hpath := ((OMA.S_mo_300118.affineGraph S).reachable_iff_reflTransGen r q).mp hrq
      clear hq hrq
      revert nq
      induction hpath with
      | refl =>
        intro nq hnq
        have hpow_eq : d ^ nq = d ^ 0 := by
          apply Nat.eq_of_mul_eq_mul_right hR_pos
          simpa [R] using hnq.symm
        have : nq = 0 := Nat.pow_right_injective hd2 hpow_eq
        omega
      | @tail x y hrx hadj ih =>
        intro ny hny
        have hrx_reach : (OMA.S_mo_300118.affineGraph S).Reachable r x :=
          ((OMA.S_mo_300118.affineGraph S).reachable_iff_reflTransGen r x).mpr hrx
        obtain ⟨nx, hnx⟩ := hpow_rel x hrx_reach
        have hnx_le : nx ≤ K := ih nx hnx
        have hny_le : ny ≤ nx + M := hstep_exp hadj hnx hny
        by_contra! hK_lt
        have hj1 : 1 ≤ ny - K := by omega
        have hjM : ny - K ≤ M := by omega
        have hmem : ny - K ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hj1, hjM⟩
        apply hmoat (ny - K) hmem
        refine ⟨y, ?_⟩
        rw [Nat.add_sub_of_le (le_of_lt hK_lt)]
        exact hny
    have hd_le : d ^ nq * R ≤ d ^ K * R :=
      Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega) hnq_le)
    have hq_le : v * q.1 + u ≤ d ^ K * R := hnq ▸ hd_le
    nlinarith
  refine ((Set.finite_Iic (d ^ K * R)).preimage (f := fun q : {q : ℕ // q.Prime} => q.1)
    Subtype.val_injective.injOn).subset ?_
  intro q hq
  exact hbound q hq
