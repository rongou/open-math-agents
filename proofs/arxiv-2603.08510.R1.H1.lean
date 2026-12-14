import OMAReductions.R_arxiv_2603_08510_R1

-- Step arxiv-2603.08510.R1.H1: hypothesis H1 of reduction arxiv-2603.08510.R1
-- Credit: @apullin

/-!
The proof works in formal power series over the field with seven elements.
Gauss's product identifies the overpartition series with an inverse theta series.
After four even dissections, a differential identity kills the residue-3 section
at the nonzero square residues modulo seven. The polynomial computations in the
proof are equalities checked by reduction in the Lean kernel.
-/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace WeiModSeven

abbrev K := ZMod 7
abbrev S := PowerSeries K

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

instance : IsTopologicalRing K where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

noncomputable section

abbrev V (d : ℕ) (f : S) (hd : d ≠ 0 := by decide) : S := expand d hd f
abbrev q : S := PowerSeries.X

@[simp] lemma vpw (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    V d (f^n) hd = V d f hd ^ n := map_pow (expand d hd) f n
@[simp] lemma va2 (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f+g) hd = V d f hd + V d g hd := map_add (expand d hd) f g
@[simp] lemma vpr (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f*g) hd = V d f hd * V d g hd := map_mul (expand d hd) f g
@[simp] lemma vs (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f-g) hd = V d f hd - V d g hd := map_sub (expand d hd) f g
@[simp] lemma vn (d : ℕ) (hd : d ≠ 0) (f : S) :
    V d (-f) hd = -V d f hd := map_neg (expand d hd) f
@[simp] lemma vo (d : ℕ) (hd : d ≠ 0) :
    V d (1 : S) hd = 1 := map_one (expand d hd)
@[simp] lemma V_nat (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    V d (n : S) hd = (n : S) := map_natCast (expand d hd) n
@[simp] lemma vc2 (d : ℕ) (hd : d ≠ 0) (f : S) :
    (V d f hd).constantCoeff = f.constantCoeff := constantCoeff_expand d hd f

lemma c7 : (7 : S) = 0 := by
  rw [show (7 : S) = C (7 : K) by exact (map_ofNat (C (R := K)) 7).symm]
  exact (congrArg (C (R := K)) (show (7 : K) = 0 by decide)).trans (map_zero C)

lemma c8 : (8 : S) = 1 := by
  linear_combination c7

lemma cv (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    coeff n (V d f hd) = if d ∣ n then coeff (n / d) f else 0 :=
  PowerSeries.coeff_expand d hd f

def U (d : ℕ) (f : S) : S := PowerSeries.mk (fun n => coeff (d * n) f)

@[simp] lemma cu (d : ℕ) (f : S) (n : ℕ) : coeff n (U d f) = coeff (d * n) f :=
  coeff_mk _ _

lemma U_V (d : ℕ) (hd : d ≠ 0) (f : S) : U d (V d f hd) = f := by
  ext n
  simp

lemma U_U (d e : ℕ) (f : S) : U d (U e f) = U (e * d) f := by
  ext n
  simp [Nat.mul_assoc]

lemma umv (d : ℕ) (hd : d ≠ 0 := by decide) (f g : S) :
    U d (f * V d g hd) = U d f * g := by
  ext n
  simp only [cu, coeff_mul]
  classical
  let t := (HasAntidiagonal.antidiagonal n).image (fun p : ℕ × ℕ => (d * p.1, d * p.2))
  have ht : t ⊆ HasAntidiagonal.antidiagonal (d * n) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    simp only [HasAntidiagonal.mem_antidiagonal] at ha ⊢
    rw [← Nat.mul_add, ha]
  have hzero (p : ℕ × ℕ) (hp : p ∈ HasAntidiagonal.antidiagonal (d * n)) (hnp : p ∉ t) :
      coeff p.1 f * coeff p.2 (V d g hd) = 0 := by
    suffices ¬ d ∣ p.2 by simp [cv, this]
    intro h
    obtain ⟨j, hj⟩ := h
    have hi : d ∣ p.1 := by
      apply (Nat.dvd_add_iff_left ⟨j, hj⟩).mpr
      rw [HasAntidiagonal.mem_antidiagonal.mp hp]
      exact dvd_mul_right d n
    obtain ⟨i, hi⟩ := hi
    apply hnp
    refine Finset.mem_image.mpr ⟨(i,j), HasAntidiagonal.mem_antidiagonal.mpr ?_,
      Prod.ext hi.symm hj.symm⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
    rw [Nat.mul_add, ← hi, ← hj, HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [← Finset.sum_subset ht hzero]
  unfold t
  rw [Finset.sum_image]
  · simp
  · intro a _ b _ hh
    exact Prod.ext
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (congrArg Prod.fst hh))
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (congrArg Prod.snd hh))

def fl : S →+* S where
  toFun f := PowerSeries.mk (fun n => (-1 : K) ^ n * coeff n f)
  map_zero' := by ext n; simp
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [coeff_one, hn]
  map_add' f g := by ext n; simp [mul_add]
  map_mul' f g := by
    ext n
    change coeff n (PowerSeries.mk (fun k => (-1 : K)^k * coeff k (f*g))) = _
    simp only [coeff_mk, coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring

@[simp] lemma cf (n : ℕ) (f : S) : coeff n (fl f) = (-1 : K) ^ n * coeff n f :=
  by change coeff n (PowerSeries.mk (fun i => (-1 : K)^i * coeff i f)) = _; rw [coeff_mk]

lemma flip_flip (f : S) : fl (fl f) = f := by
  ext n
  simp only [cf, ← mul_assoc, ← mul_pow]
  simp

lemma te (f : S) : 2 * V 2 (U 2 f) = f + fl f := by
  ext n
  simp only [map_add, cf]
  rw [show (2 : S) = C (2 : K) by exact (map_ofNat (C (R := K)) 2).symm, coeff_C_mul, cv]
  by_cases hn : 2 ∣ n
  · obtain ⟨j, rfl⟩ := hn
    rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left _ (by decide), cu, pow_mul]
    norm_num [two_mul]
  · have hodd : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg hn, hodd, pow_add, pow_mul]
    simp

lemma vm (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) (f : S) :
    V d (V e f he) hd = V (d * e) f (Nat.mul_ne_zero hd he) :=
  (PowerSeries.expand_mul d hd e he f).symm

lemma frob (f : S) : f ^ 7 = V 7 f := by
  have h := MvPowerSeries.map_frobenius_expand (R := K) (σ := Unit) 7 (by decide) (f := f)
  have hid : frobenius K 7 = RingHom.id K := by
    ext x
    change x ^ 7 = x
    exact ZMod.pow_card x
  rw [hid, MvPowerSeries.map_id] at h
  exact h.symm

def D : Derivation K S S := q • PowerSeries.derivative K

@[simp] lemma cd (f : S) (n : ℕ) : coeff n (D f) = (n : K) * coeff n f := by
  cases n with
  | zero => simp [D, coeff_zero_eq_constantCoeff]
  | succ n =>
    simp [D, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

lemma D_V (d : ℕ) (hd : d ≠ 0) (f : S) :
    D (V d f hd) = (d : S) * V d (D f) hd := by
  ext n
  rw [show (d : S) = C (d : K) by simp, coeff_C_mul]
  simp only [cd, cv]
  by_cases hn : d ∣ n
  · obtain ⟨j, rfl⟩ := hn
    simp [mul_assoc, hd]
  · simp [hn]

lemma dm (f g : S) : D (f * g) = D f * g + f * D g := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

lemma dp (f : S) (n : ℕ) : D (f ^ n) = (n : S) * f ^ (n - 1) * D f := by
  simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc, mul_left_comm] using D.leibniz_pow f n


open PowerSeries.WithPiTopology

lemma cont_U (d : ℕ) : Continuous (U d) := by
  exact continuous_pi fun i => by
    change Continuous (fun f : S => coeff (d * i ()) (f))
    exact continuous_coeff K _

lemma cont_V (d : ℕ) (hd : d ≠ 0 := by decide) : Continuous (V d · hd) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n,rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (V d f hd))
  by_cases h : d ∣ n
  · simp only [cv, if_pos h]
    exact continuous_coeff K _
  · simp only [cv, if_neg h]
    exact continuous_const

lemma cfl : Continuous (fl : S → S) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n,rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (fl f))
  simp only [cf]
  exact (continuous_of_discreteTopology (f := fun a : K => (-1 : K)^n*a)).comp
    (continuous_coeff K n)

def UAdd (d : ℕ) : S →+ S where
  toFun := U d
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp

lemma U_tsum {ι : Type*} {f : ι → S} (hf : Summable f) (d : ℕ) :
    U d (∑' a, f a) = ∑' a, U d (f a) :=
  hf.map_tsum (UAdd d) (cont_U d)

def mo (n : ℕ) (w : K := 1) : S := PowerSeries.monomial n w

@[simp] lemma cmo (n m : ℕ) (w : K) :
    coeff n (mo m w) = if n = m then w else 0 := by
  simp [mo, coeff_monomial, eq_comm]

lemma mmo (n m : ℕ) (w z : K) : mo n w * mo m z = mo (n + m) (w * z) := by
  simp only [mo, monomial_eq_C_mul_X_pow, map_mul, pow_add]
  ring

lemma umo (d n : ℕ) (hd : d ≠ 0) (w : K) :
    U d (mo n w) = if d ∣ n then mo (n / d) w else 0 := by
  ext j
  simp only [cu, cmo]
  by_cases h : d ∣ n
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos (dvd_mul_right d a), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), cmo]
    simp [Nat.mul_left_cancel_iff, hd]
  · rw [if_neg h, map_zero, if_neg]
    exact fun he => h ⟨j, he.symm⟩

lemma fmo (n : ℕ) (w : K) : fl (mo n w) = mo n ((-1) ^ n * w) := by
  ext j
  by_cases h : j = n <;> simp [h]

lemma summable_mono {ι : Type*} (n : ι → ℕ) (w : ι → K)
    (hf : ∀ a, Set.Finite {i | n i ≤ a}) : Summable (fun i => mo (n i) (w i)) := by
  rw [summable_iff_summable_coeff]
  intro a
  apply summable_of_hasFiniteSupport
  refine (hf a).subset ?_
  intro i hi
  have h : a = n i := by
    by_contra hn
    exact hi (by simp [hn])
  simp [← h]

def sq (j : ℤ) : ℕ := j.natAbs ^ 2

lemma csq (j : ℤ) : (sq j : ℤ) = j^2 := by simp [sq, Int.natAbs_sq]

lemma sm2 (j : ℤ) : (sq j : ℤ) % 2 = j % 2 := by
  rw [csq, pow_two, Int.mul_emod]
  have : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

lemma als (j : ℤ) : j.natAbs ≤ sq j := by
  unfold sq
  cases Nat.eq_zero_or_pos j.natAbs with
  | inl h => simp [h]
  | inr h => nlinarith

lemma fsl (n : ℕ) : Set.Finite {j : ℤ | sq j ≤ n} := by
  refine (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset ?_
  intro j hj
  have h := (als j).trans hj
  change -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)
  omega

def A : S := ∑' j : ℤ, mo (sq j)
def B : S := fl A

lemma sa : Summable (fun j : ℤ => mo (sq j)) :=
  summable_mono sq (fun _ => 1) fsl

lemma B_sum : B = ∑' j : ℤ, mo (sq j) ((-1) ^ sq j) := by
  rw [B, A, sa.map_tsum fl cfl]
  simp_rw [fmo, mul_one]

lemma sb : Summable (fun j : ℤ => mo (sq j) ((-1) ^ sq j)) :=
  summable_mono sq (fun _ => _) fsl

lemma cth (n : ℕ) (w : ℤ → K) :
    coeff n (∑' j : ℤ, mo (sq j) (w j)) = ∑' j : ℤ, if n = sq j then w j else 0 := by
  rw [(summable_mono sq w fsl).map_tsum _ (continuous_coeff K n)]
  simp_rw [cmo]

lemma ca0 : coeff 0 A = 1 := by
  rw [A, cth]
  rw [tsum_eq_single 0]
  · simp [sq]
  · intro j hj
    have hh : sq j ≠ 0 := by simpa [sq] using hj
    simp [hh.symm]

lemma ca1 : coeff 1 A = 2 := by
  rw [A, cth, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    decide
  · intro j hj
    have hn : (1 : ℕ) ≠ sq j := by
      intro h
      have hi := csq j
      rw [← h] at hi
      have hh : (j - 1) * (j + 1) = 0 := by rw [show (j-1)*(j+1) = j^2 - 1 by ring, ← hi]; decide
      rcases mul_eq_zero.mp hh with h1 | h1 <;> apply hj <;> simp [show j = 1 ∨ j = -1 by omega]
    simp [hn]

lemma cA : A.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ca0]

lemma cB : B.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, cf, ca0]
  simp

lemma uA : IsUnit A := isUnit_iff_constantCoeff.mpr (by simp [cA])
lemma uB : IsUnit B := isUnit_iff_constantCoeff.mpr (by simp [cB])

lemma np2 (n : ℕ) : (-1 : K)^n = (-1 : K)^(n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega, pow_add, pow_mul]
  simp

lemma scg {n m : ℕ} (h : n % 2 = m % 2) : (-1 : K)^n = (-1 : K)^m := by
  rw [np2 n, np2 m, h]

def evenInt : ℤ ≃ {j : ℤ // (2 : ℤ) ∣ j} where
  toFun k := ⟨2*k, dvd_mul_right 2 k⟩
  invFun j := j.val / 2
  left_inv k := by simp
  right_inv j := by
    apply Subtype.ext
    exact Int.mul_ediv_cancel' j.property

def epw (p : ℤ × ℤ) : ℕ := sq p.1 + sq p.2

lemma fpl (n : ℕ) : Set.Finite {p : ℤ × ℤ | epw p ≤ n} := by
  refine ((fsl n).prod (fsl n)).subset ?_
  intro p hp
  change sq p.1 ≤ n ∧ sq p.2 ≤ n
  change sq p.1 + sq p.2 ≤ n at hp
  omega

lemma psu (w : ℤ × ℤ → K) :
    Summable (fun p => mo (epw p) (w p)) :=
  summable_mono epw w fpl

lemma ume {α : Type*} (w : α → ℕ) (s : α → K)
    (hs : Summable (fun j => mo (w j) (s j))) :
    U 2 (∑' j, mo (w j) (s j)) =
      ∑' j : {j // 2 ∣ w j}, mo (w j.val / 2) (s j.val) := by
  rw [U_tsum hs]
  simp_rw [umo 2 _ (by decide)]
  trans (∑' j, Set.indicator {j | 2 ∣ w j} (fun j => mo (w j / 2) (s j)) j)
  · refine tsum_congr fun j => ?_
    by_cases h : 2 ∣ w j <;> simp [Set.indicator, h]
  · exact (_root_.tsum_subtype {j | 2 ∣ w j} (fun j => mo (w j / 2) (s j))).symm

lemma sei (j : ℤ) : 2 ∣ sq j ↔ (2 : ℤ) ∣ j := by
  rw [Nat.dvd_iff_mod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have h := sm2 j
  omega

lemma U_A : U 2 A = V 2 A := by
  rw [A, ume sq (fun _ => 1) sa]
  let e : ℤ ≃ {j : ℤ // 2 ∣ sq j} := evenInt.trans (Equiv.subtypeEquiv (Equiv.refl ℤ)
    (fun j => (sei j).symm))
  rw [← e.tsum_eq]
  have he : V 2 (∑' j : ℤ, mo (sq j)) = ∑' j : ℤ, V 2 (mo (sq j)) :=
    sa.map_tsum (expand 2 (by decide)) (cont_V 2)
  rw [he]
  refine tsum_congr fun j => ?_
  have hj : sq (2*j) = 4 * sq j := by
    exact_mod_cast (show (sq (2*j) : ℤ) = (4 : ℤ) * (sq j : ℤ) by simp only [csq]; ring)
  change mo (sq (2*j) / 2) = V 2 (mo (sq j))
  simp [hj, mo, show 4 * sq j / 2 = 2 * sq j by omega]

def rot : (ℤ × ℤ) ≃ {p : ℤ × ℤ // 2 ∣ epw p} where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), by
    have hn : (epw (p.1+p.2,p.1-p.2) : ℤ) =
        2 * (epw p : ℤ) := by
      simp only [epw, Prod.fst, Prod.snd, Nat.cast_add, csq]
      ring
    exact ⟨epw p, by exact_mod_cast hn⟩⟩
  invFun p := ((p.val.1 + p.val.2) / 2, (p.val.1 - p.val.2) / 2)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    have hh := p.prop
    have h₁ := sm2 p.val.1
    have h₂ := sm2 p.val.2
    rw [epw, Nat.dvd_iff_mod_eq_zero] at hh
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

lemma rot_weight (p : ℤ × ℤ) : epw (rot p).val / 2 = epw p := by
  have hn : (epw (rot p).val : ℤ) = 2 * (epw p : ℤ) := by
    change ((sq (p.1+p.2) + sq (p.1-p.2) : ℕ) : ℤ) = _
    simp only [epw, Nat.cast_add, csq]
    ring
  omega

lemma A_mul_A : A * A = ∑' p : ℤ × ℤ, mo (epw p) := by
  unfold A
  rw [Summable.tsum_mul_tsum sa sa]
  · simp [mmo, epw]
  · simpa [mmo, epw] using psu (fun _ => 1)

lemma A_mul_B : A * B = ∑' p : ℤ × ℤ, mo (epw p) ((-1) ^ sq p.2) := by
  rw [B_sum]
  unfold A
  rw [Summable.tsum_mul_tsum sa sb]
  · simp [mmo, epw]
  · simpa [mmo, epw] using psu (fun p => (-1) ^ sq p.2)

lemma B_mul_B : B * B = ∑' p : ℤ × ℤ, mo (epw p) ((-1) ^ epw p) := by
  rw [B_sum, Summable.tsum_mul_tsum sb sb]
  · simp [mmo, epw, pow_add]
  · simpa [mmo, epw, pow_add] using psu (fun p => (-1) ^ epw p)

lemma U_AA : U 2 (A * A) = A * A := by
  rw [A_mul_A, ume _ _ (psu (fun _ => 1)), ← rot.tsum_eq]
  simp only [rot_weight]

lemma U_AB : U 2 (A * B) = B * B := by
  rw [A_mul_B, ume _ _ (psu (fun p => (-1) ^ sq p.2)), ← rot.tsum_eq, B_mul_B]
  refine tsum_congr fun p => ?_
  rw [rot_weight]
  apply congrArg (fun a => mo (epw p) a)
  apply scg
  change sq (p.1 - p.2) % 2 = epw p % 2
  have h₁ := sm2 p.1
  have h₂ := sm2 p.2
  have h₃ := sm2 (p.1-p.2)
  unfold epw
  omega

lemma two_cancel {a b : S} (h : 2 * a = 2 * b) : a = b := by
  have hh : (2 : S) ≠ 0 := by
    intro hz
    have := congrArg (constantCoeff (R := K)) hz
    simp only [map_ofNat, map_zero] at this
    exact (by decide : (2 : K) ≠ 0) this
  exact mul_left_cancel₀ hh h

lemma theta_add : A + B = 2 * V 4 A := by
  calc
    A + B = 2 * V 2 (U 2 A) := (te A).symm
    _ = 2 * V 4 A := by rw [U_A, vm]

lemma dup_add : A^2 + B^2 = 2 * (V 2 A)^2 := by
  have h := (te (A*A)).symm
  simpa [B, pow_two, U_AA] using h

lemma dup_mul : A * B = (V 2 B)^2 := by
  have h := te (A*B)
  rw [map_mul, show fl A = B from rfl, show fl B = A from flip_flip A,
    mul_comm B A, ← two_mul, U_AB, ← pow_two] at h
  simp only [V, map_pow] at h
  exact two_cancel h.symm

lemma odd_sq2 : (A - V 4 A)^2 = 2 * V 2 (V 4 A) * (V 2 A - V 2 (V 4 A)) := by
  have hB : B = 2 * V 4 A - A := by linear_combination theta_add
  have hb2 := congrArg (expand (R := K) 2 (by decide)) theta_add
  simp only [map_add, map_mul, map_ofNat] at hb2
  change V 2 A + V 2 B = 2 * V 2 (V 4 A) at hb2
  have hB2 : V 2 B = 2 * V 2 (V 4 A) - V 2 A := by linear_combination hb2
  have h3 := dup_add
  have h4 := dup_mul
  rw [hB] at h3
  rw [hB2, hB] at h4
  apply two_cancel
  apply two_cancel
  linear_combination h3 - 2 * h4


lemma coeff_one_mul (f g : S) :
    coeff 1 (f*g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, show HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} by decide,
    Finset.sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ × ℕ))), Finset.sum_singleton]

lemma coeff_one_pow (f : S) (hf : f.constantCoeff = 1) (n : ℕ) :
    coeff 1 (f^n) = (n : K) * coeff 1 f := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_one_mul, ih]
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, hf, one_pow, one_mul, mul_one,
      Nat.cast_succ, add_mul]
    ring

lemma coeff_B_one : coeff 1 B = -(2 : K) := by
  rw [B, cf, ca1]
  ring

lemma fix_expand2 (f : S) (h : f = V 2 f) : f = C f.constantCoeff := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeff_zero_eq_constantCoeff]
    · have hc := congrArg (coeff n) h
      rw [cv] at hc
      rw [coeff_C, if_neg hn.ne']
      by_cases hd : 2 ∣ n
      · rw [hc, if_pos hd, ih (n/2) (by omega), coeff_C]
        have hh : n/2 ≠ 0 := by
          obtain ⟨i,hi⟩ := hd
          omega
        simp [hh]
      · simpa [hd] using hc

/-- A Hasse invariant deduced solely from theta duplication in characteristic seven. -/
def hasse (f g : S) := -(f^4+g^4)^3 + (f^4+g^4)*(f*g)^4

lemma fourth_sum : A^4 + B^4 = 4*(V 2 A)^4 - 2*(V 2 B)^4 := by
  linear_combination
    (A^2+B^2+2*(V 2 A)^2)*dup_add - 2*(A*B+(V 2 B)^2)*dup_mul

lemma hasse_fixed : hasse A B = V 2 (hasse A B) := by
  unfold hasse
  simp only [map_add, map_mul, map_pow, map_neg]
  change -(A^4+B^4)^3 + (A^4+B^4)*(A*B)^4 =
    -((V 2 A)^4+(V 2 B)^4)^3 + ((V 2 A)^4+(V 2 B)^4)*(V 2 A*V 2 B)^4
  rw [fourth_sum, dup_mul]
  linear_combination (-9*(V 2 A)^12 + 14*(V 2 A)^8*(V 2 B)^4 -
    6*(V 2 A)^4*(V 2 B)^8 + (V 2 B)^12) * c7

lemma hasse_one : hasse A B = 1 := by
  rw [fix_expand2 _ hasse_fixed]
  simp only [hasse, map_add, map_mul, map_pow, map_neg, cA, cB, one_pow]
  have hh : -(1 + 1 : K) ^ 3 + (1+1) * (1*1)^4 = 1 := by decide
  simpa only [map_add, map_mul, map_pow, map_neg, map_one] using congrArg (C (R := K)) hh

def logD (f : S) := D f * f⁻¹

lemma D_log (f : S) (hf : f.constantCoeff = 1) : D f = f * logD f := by
  have h := PowerSeries.mul_inv_cancel f (by simp [hf])
  unfold logD
  rw [mul_left_comm, h, mul_one]

lemma dvl (d : ℕ) (hd : d ≠ 0) (f : S) (hf : f.constantCoeff = 1) :
    D (V d f hd) = (d : S) * V d f hd * V d (logD f) hd := by
  rw [D_V, D_log f hf, show V d (f * logD f) hd = V d f hd * V d (logD f) hd from map_mul _ _ _]
  ring

lemma const_D (f : S) : (D f).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cd]
  simp

@[simp] lemma D_nat (n : ℕ) : D (n : S) = 0 := D.map_natCast n

lemma logD_zero (f : S) : coeff 0 (logD f) = 0 := by
  simp [logD, coeff_zero_eq_constantCoeff, const_D]

lemma logD_one (f : S) (hf : f.constantCoeff = 1) : coeff 1 (logD f) = coeff 1 f := by
  simp [logD, coeff_one_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv, hf]

lemma logB_expand : logD A + logD B = 4 * V 2 (logD B) := by
  have h := congrArg D dup_mul
  rw [dm, dp, D_log A cA, D_log B cB, dvl 2 (by decide) B cB] at h
  norm_num at h
  have he : (A*B) * (logD A + logD B - 4*V 2 (logD B)) = 0 := by
    linear_combination h - 4 * V 2 (logD B) * dup_mul
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero uA.ne_zero uB.ne_zero))

lemma logA_expand :
    2*(A^2+B^2)*V 2 (logD A) = A^2*logD A + B^2*logD B := by
  have h := congrArg D dup_add
  rw [map_add, dp, dp, dm, dp, D_log A cA, D_log B cB,
    dvl 2 (by decide) A cA] at h
  rw [show D (2 : S) = 0 from D_nat 2] at h
  norm_num at h
  apply two_cancel
  linear_combination -h + 4*V 2 (logD A)*dup_add

def thetaErr : S := 4*(logD B-logD A) + (A^4-B^4)

lemma thetaErr_expand :
    4 * (A^2+B^2) * V 2 thetaErr = (A^2-B^2)*thetaErr := by
  have h₁ : 4*(A^2+B^2)*(V 2 (logD B) - V 2 (logD A)) =
       (A^2-B^2)*(logD B-logD A) := by
    linear_combination -(A^2+B^2)*logB_expand - 2*logA_expand
  have h₂ : 4*((V 2 A)^4-(V 2 B)^4) = (A^2-B^2)^2 := by
    linear_combination -(A^2+B^2+2*(V 2 A)^2)*dup_add +
      4*(A*B+(V 2 B)^2)*dup_mul
  unfold thetaErr
  simp only [map_add, map_mul, map_sub, map_ofNat, map_pow]
  change 4*(A^2+B^2)*(4*(V 2 (logD B)-V 2 (logD A))+((V 2 A)^4-(V 2 B)^4)) =
    (A^2-B^2)*(4*(logD B-logD A)+(A^4-B^4))
  linear_combination 4*h₁+(A^2+B^2)*h₂

lemma thetaErr_zero : thetaErr = 0 := by
  have hcoeff0 : coeff 0 thetaErr = 0 := by
    simp [thetaErr, coeff_zero_eq_constantCoeff, cA, cB, logD, const_D]
  have hcoeff1 : coeff 1 thetaErr = 0 := by
    simp only [thetaErr, map_add, map_sub, ← map_ofNat (C (R := K)) 4, coeff_C_mul,
      logD_one _ cA, logD_one _ cB, coeff_one_pow _ cA, coeff_one_pow _ cB,
      ca1, coeff_B_one, Nat.cast_ofNat]
    ring
  by_contra hE
  have hlo : (2 : ℕ∞) ≤ thetaErr.order := by
    apply nat_le_order
    intro i hi
    interval_cases i <;> assumption
  have hs : (4*(A^2+B^2)).order = 0 := by
    apply le_antisymm (order_le 0 ?_) zero_le
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_pow, map_ofNat,
      cA, cB]
    decide
  have ht : (A^2-B^2).order = 1 := by
    apply le_antisymm (order_le 1 ?_) (nat_le_order _ 1 ?_)
    · rw [map_sub, coeff_one_pow _ cA, coeff_one_pow _ cB, ca1, coeff_B_one]
      decide
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [coeff_zero_eq_constantCoeff, cA, cB]
  have h := congrArg order thetaErr_expand
  rw [order_mul, hs, zero_add, order_mul, ht, order_expand, ← coe_toNat_order hE] at h
  have hnat : 2 * thetaErr.order.toNat = 1 + thetaErr.order.toNat := by
    rw [two_nsmul] at h
    have hh : thetaErr.order.toNat + thetaErr.order.toNat = 1 + thetaErr.order.toNat := by exact_mod_cast h
    omega
  have hlen : 2 ≤ thetaErr.order.toNat := by
    exact_mod_cast (show (2 : ℕ∞) ≤ (thetaErr.order.toNat : ℕ∞) by rwa [coe_toNat_order hE])
  omega

lemma theta_log : 4*(logD B-logD A) = -(A^4-B^4) := by
  have h := thetaErr_zero
  unfold thetaErr at h
  linear_combination h

lemma D_pow_scaled (s a b : S) (h : a*D s = s*b) (n : ℕ) :
    a*D (s^n) = s^n*((n : S)*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, dm, Nat.cast_succ]
    linear_combination s*ih+s^n*h


/- The two colours of distinct odd parts form a charged pair. Sliding the boundary
   by one raises the charge by one and the energy by twice the old charge plus one. -/
abbrev OddPair := Finset ℕ × Finset ℕ

def popOdd (s : Finset ℕ) : Finset ℕ :=
  s.preimage Nat.succ Nat.succ_injective.injOn

def pushOdd (addZero : Bool) (s : Finset ℕ) : Finset ℕ :=
  if addZero then insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩)
  else s.map ⟨Nat.succ, Nat.succ_injective⟩

@[simp] lemma mem_popOdd (s : Finset ℕ) (x : ℕ) :
    x ∈ popOdd s ↔ x + 1 ∈ s := by
  simp [popOdd, Nat.succ_eq_add_one]

@[simp] lemma mem_pushOdd_zero (b : Bool) (s : Finset ℕ) :
    0 ∈ pushOdd b s ↔ b = true := by
  cases b <;> simp [pushOdd, Finset.mem_map]

@[simp] lemma mem_pushOdd_succ (b : Bool) (s : Finset ℕ) (x : ℕ) :
    x+1 ∈ pushOdd b s ↔ x ∈ s := by
  cases b <;> simp [pushOdd, Finset.mem_map, Nat.succ_eq_add_one]

@[simp] lemma pop_pushOdd (b : Bool) (s : Finset ℕ) : popOdd (pushOdd b s) = s := by
  ext x
  simp

lemma push_popOdd (s : Finset ℕ) : pushOdd (decide (0 ∈ s)) (popOdd s) = s := by
  ext x
  cases x <;> simp

def oddShift : OddPair ≃ OddPair where
  toFun p := (pushOdd (decide (0 ∉ p.2)) p.1, popOdd p.2)
  invFun p := (popOdd p.1, pushOdd (decide (0 ∉ p.1)) p.2)
  left_inv := by
    rintro ⟨u,v⟩
    have h := push_popOdd v
    by_cases hz : 0 ∈ v <;> simpa [hz] using congrArg (fun s => (u,s)) h
  right_inv := by
    rintro ⟨u,v⟩
    have h := push_popOdd u
    by_cases hz : 0 ∈ u <;> simpa [hz] using congrArg (fun s => (s,v)) h

def oddWeight (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2*i+1)
def energy (p : OddPair) : ℕ := oddWeight p.1 + oddWeight p.2
def charge (p : OddPair) : ℤ := (p.1.card : ℤ) - p.2.card

lemma card_pushOdd (b : Bool) (s : Finset ℕ) :
    (pushOdd b s).card = s.card + (if b then 1 else 0) := by
  cases b <;> simp [pushOdd, Finset.card_insert_of_notMem, Finset.mem_map]

lemma weight_pushOdd (b : Bool) (s : Finset ℕ) :
    oddWeight (pushOdd b s) = oddWeight s + 2*s.card + (if b then 1 else 0) := by
  have hmap : ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, (2*i+1) =
      oddWeight s + 2*s.card := by
    rw [Finset.sum_map, oddWeight]
    simp only [Function.Embedding.coeFn_mk]
    rw [show (fun i : ℕ => 2*i.succ+1) = fun i => (2*i+1)+2 by ext i; omega,
      Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  cases b
  · simpa [pushOdd, oddWeight] using hmap
  · have hh : (0 : ℕ) ∉ s.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp [Finset.mem_map]
    simp [pushOdd, oddWeight, Finset.sum_insert hh, hmap, Nat.add_comm 1]

lemma shift_charge (p : OddPair) : charge (oddShift p) = charge p + 1 := by
  rcases p with ⟨u,v⟩
  have h := congrArg Finset.card (push_popOdd v)
  rw [card_pushOdd] at h
  change ((pushOdd (decide (0 ∉ v)) u).card : ℤ) - (popOdd v).card =
    (u.card : ℤ) - v.card + 1
  rw [card_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at h ⊢ <;> omega

lemma shift_energy (p : OddPair) :
    (energy (oddShift p) : ℤ) = energy p + 2 * charge p + 1 := by
  rcases p with ⟨u,v⟩
  have hc := congrArg Finset.card (push_popOdd v)
  have hw := congrArg oddWeight (push_popOdd v)
  rw [card_pushOdd] at hc
  rw [weight_pushOdd] at hw
  change (↑(oddWeight (pushOdd (decide (0 ∉ v)) u) + oddWeight (popOdd v)) : ℤ) =
    ↑(oddWeight u + oddWeight v) + 2 * ((u.card : ℤ) - v.card) + 1
  rw [weight_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at hc hw ⊢ <;> omega

lemma finite_oddWeight_le (n : ℕ) : Set.Finite {s : Finset ℕ | oddWeight s ≤ n} := by
  refine ((range (n+1)).powerset.finite_toSet).subset ?_
  intro s hs
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro i hi
  have hz : 2*i+1 ≤ oddWeight s := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun j _ => Nat.zero_le _) hi
  simp only [Set.mem_setOf_eq] at hs
  rw [mem_range]
  omega

lemma finite_energy_le (n : ℕ) : Set.Finite {p : OddPair | energy p ≤ n} := by
  refine ((finite_oddWeight_le n).prod (finite_oddWeight_le n)).subset ?_
  intro p hp
  change oddWeight p.1 ≤ n ∧ oddWeight p.2 ≤ n
  change oddWeight p.1 + oddWeight p.2 ≤ n at hp
  omega

lemma mono_one (n : ℕ) : mo n = q^n := by
  simp [mo, monomial_eq_C_mul_X_pow]

lemma energy_summable : Summable (fun p : OddPair => q ^ energy p) := by
  simpa only [mono_one] using summable_mono energy (fun _ => 1) finite_energy_le

def chargeSeries (j : ℤ) : S := ∑' p : {p : OddPair // charge p = j}, q^energy p.val

lemma charge_summable (j : ℤ) :
    Summable (fun p : {p : OddPair // charge p = j} => q^energy p.val) := by
  simp_rw [← mono_one]
  apply summable_mono
  intro n
  exact (finite_energy_le n).preimage Subtype.val_injective.injOn

lemma charge_rec (n : ℕ) : chargeSeries (↑(n+1)) = q^(2*n+1) * chargeSeries n := by
  have hshift (p : OddPair) : charge p = (n : ℤ) ↔ charge (oddShift p) = (↑(n+1) : ℤ) := by
    rw [shift_charge]
    omega
  let e : {p : OddPair // charge p = (n : ℤ)} ≃ {p : OddPair // charge p = (↑(n+1) : ℤ)} :=
    Equiv.subtypeEquiv oddShift hshift
  conv_lhs => rw [chargeSeries, ← e.tsum_eq]
  rw [chargeSeries, ← (charge_summable n).tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hp := p.prop
  have h := shift_energy p.val
  change q^energy (oddShift p.val) = q^(2*n+1)*q^energy p.val
  rw [← pow_add]
  congr 1
  omega

lemma charge_neg (j : ℤ) : chargeSeries (-j) = chargeSeries j := by
  let e : {p : OddPair // charge p = j} ≃ {p : OddPair // charge p = -j} :=
    Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun p => by
      change charge p = j ↔ (p.2.card : ℤ) - p.1.card = -j
      unfold charge
      omega)
  conv_lhs => rw [chargeSeries, ← e.tsum_eq]
  unfold chargeSeries
  refine tsum_congr fun p => ?_
  change q^(oddWeight p.val.2 + oddWeight p.val.1) = _
  rw [Nat.add_comm]
  rfl

lemma charge_closed (j : ℤ) : chargeSeries j = q^sq j * chargeSeries 0 := by
  have h (n : ℕ) : chargeSeries n = q^(n^2) * chargeSeries 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [charge_rec, ih, ← mul_assoc, ← pow_add]
      congr 2
      ring
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    simpa [sq] using h j
  · have hj' : 0 ≤ -j := by omega
    have hh : (-j : ℤ) = j.natAbs := by
      rw [← Int.natAbs_neg j, Int.natAbs_of_nonneg hj']
    rw [← charge_neg j, hh, h]
    rfl

lemma even_energy_at_zero (p : {p : OddPair // charge p = 0}) : 2 ∣ energy p.val := by
  have h (s : Finset ℕ) : oddWeight s = 2 * (∑ i ∈ s, i) + s.card := by
    simp [oddWeight, Finset.sum_add_distrib, Finset.mul_sum]
  have hp := p.prop
  unfold charge at hp
  obtain ⟨p,hp⟩ := p
  rw [energy, h, h, Nat.dvd_iff_mod_eq_zero]
  omega

lemma charge_zero_even : fl (chargeSeries 0) = chargeSeries 0 := by
  rw [chargeSeries, (charge_summable 0).map_tsum fl cfl]
  refine tsum_congr fun p => ?_
  have hp := even_energy_at_zero p
  obtain ⟨m,hm⟩ := hp
  rw [← mono_one, fmo, hm, pow_mul]
  norm_num

lemma energy_eq_zero (p : OddPair) : energy p = 0 ↔ p = (∅,∅) := by
  have hw (s : Finset ℕ) (hs : oddWeight s = 0) : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h : 2*i+1 ≤ oddWeight s := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun _ _ => Nat.zero_le _) hi
    omega
  constructor
  · intro h
    exact Prod.ext (hw _ (by simpa [energy] using (Nat.add_eq_zero_iff.mp h).1))
      (hw _ ((Nat.add_eq_zero_iff.mp h).2))
  · rintro rfl
    simp [energy, oddWeight]

lemma charge_zero_const : (chargeSeries 0).constantCoeff = 1 := by
  let p : {p : OddPair // charge p = 0} := ⟨(∅,∅), by simp [charge]⟩
  rw [← coeff_zero_eq_constantCoeff_apply, chargeSeries,
    (charge_summable 0).map_tsum _ (continuous_coeff K 0)]
  rw [tsum_eq_single p]
  · simp [p, energy, oddWeight]
  · intro j hj
    have h : energy j.val ≠ 0 := fun h => hj (Subtype.ext ((energy_eq_zero _).mp h))
    simp [coeff_X_pow, h, h.symm]

lemma sum_energy : (∑' p : OddPair, q^energy p) = A * chargeSeries 0 := by
  let e := Equiv.sigmaFiberEquiv charge
  rw [← e.tsum_eq]
  have hs : Summable (fun p : (j : ℤ) × {p : OddPair // charge p = j} => q^energy (e p)) := by
    simp_rw [← mono_one]
    apply summable_mono
    intro n
    exact (finite_energy_le n).preimage e.injective.injOn
  have he : (∑' p : (j : ℤ) × {p : OddPair // charge p = j}, q^energy (e p)) =
      ∑' j : ℤ, chargeSeries j :=
    Summable.tsum_sigma' (f := fun p : (j : ℤ) × {p : OddPair // charge p = j} => q^energy p.2.val)
      charge_summable hs
  rw [he]
  rw [show (∑' j : ℤ, chargeSeries j) = (∑' j : ℤ, q^sq j * chargeSeries 0) from
    tsum_congr charge_closed]
  have ha : Summable (fun j : ℤ => q^sq j) := by simpa only [mono_one] using sa
  simpa only [A, mono_one] using ha.tsum_mul_right (chargeSeries 0)

open Filter Topology

def pfactor (a : K) (d e i : ℕ) : S := 1 + mo (d*i+e) a
def pprod (a : K) (d e : ℕ) : S := ∏' i : ℕ, pfactor a d e i

lemma prod_terms_summable (a : K) (d e : ℕ) (hd : 0 < d := by decide) :
    Summable (fun s : Finset ℕ => ∏ i ∈ s, mo (d*i+e) a) := by
  apply WithPiTopology.summable_prod_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n+1, fun i hi => ?_⟩
  have h : (↑(d*i+e) : ℕ∞) ≤ (mo (d*i+e) a).order := by
    rw [mo, monomial_eq_C_mul_X_pow]
    have := le_order_mul (C a) (q^(d*i+e))
    rw [order_X_pow] at this
    exact le_add_self.trans this
  refine lt_of_lt_of_le ?_ h
  exact_mod_cast (show n < d*i+e by
    have := Nat.le_mul_of_pos_left i hd
    omega)

lemma pprod_has (a : K) (d e : ℕ) (hd : 0 < d := by decide) :
    HasProd (pfactor a d e) (pprod a d e) :=
  (multipliable_one_add_of_summable_prod (prod_terms_summable a d e hd)).hasProd

lemma pprod_const (a : K) (d e : ℕ) (hd : 0 < d := by decide) (he : 0 < e := by decide) :
    (pprod a d e).constantCoeff = 1 := by
  unfold pprod
  rw [(pprod_has a d e hd).multipliable.map_tprod (constantCoeff (R := K))
    (continuous_constantCoeff K)]
  have hh (i : ℕ) : (pfactor a d e i).constantCoeff = 1 := by
    have hp : 0 ≠ d*i+e := by omega
    rw [pfactor,map_add,map_one,← coeff_zero_eq_constantCoeff_apply,cmo,if_neg hp,add_zero]
  simp [hh]

lemma pprod_V (a : K) (d e k : ℕ) (hd : 0 < d := by decide) (hk : k ≠ 0 := by decide) :
    V k (pprod a d e) hk = pprod a (k*d) (k*e) := by
  unfold pprod V
  rw [(pprod_has a d e hd).multipliable.map_tprod (expand k hk) (cont_V k hk)]
  refine tprod_congr fun i => ?_
  simp [pfactor, mo, Nat.mul_add, Nat.mul_assoc]

lemma flip_V2 (f : S) : fl (V 2 f) = V 2 f := by
  ext n
  simp only [cf, cv]
  by_cases h : 2 ∣ n
  · obtain ⟨j,rfl⟩ := h
    simp [pow_mul]
  · simp [h]

lemma odd_prod_flip : fl (pprod 1 2 1) = pprod (-1) 2 1 := by
  unfold pprod
  rw [(pprod_has 1 2 1).multipliable.map_tprod fl cfl]
  refine tprod_congr fun i => ?_
  simp [pfactor, fmo, pow_add, pow_mul]

lemma pprod_pm (d e : ℕ) (hd : 0 < d := by decide) :
    pprod 1 d e * pprod (-1) d e = V 2 (pprod (-1) d e) := by
  rw [pprod_V (-1) d e 2 hd]
  symm
  apply HasProd.tprod_eq
  refine ((pprod_has 1 d e hd).mul (pprod_has (-1) d e hd)).congr_fun ?_
  intro i
  have hneg : mo (d*i+e) (-1) = -q^(d*i+e) := by
    simp [mo, monomial_eq_C_mul_X_pow]
  have hneg' : mo ((2*d)*i+2*e) (-1) = -q^((2*d)*i+2*e) := by
    simp [mo, monomial_eq_C_mul_X_pow]
  rw [pfactor, pfactor, pfactor, mono_one, hneg, hneg',
    show 2*d*i+2*e = (d*i+e)+(d*i+e) by ring, pow_add]
  ring

lemma pprod_split :
    pprod (-1) 1 1 = pprod (-1) 2 1 * V 2 (pprod (-1) 1 1) := by
  rw [pprod_V (-1) 1 1 2]
  apply HasProd.tprod_eq
  have h₁ : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2*k)) (pprod (-1) 2 1) := by
    exact (pprod_has (-1) 2 1).congr_fun (fun i => by simp [pfactor])
  have h₂ : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2*k+1)) (pprod (-1) (2*1) (2*1)) := by
    exact (pprod_has (-1) 2 2).congr_fun (fun i => by simp [pfactor, Nat.add_assoc])
  exact h₁.even_mul_odd h₂

lemma odd_plus_sq :
    pprod 1 2 1 ^ 2 = ∑' p : OddPair, q^energy p := by
  have hs : Summable (fun s : Finset ℕ => ∏ i ∈ s, mo (2*i+1)) :=
    prod_terms_summable 1 2 1
  have hterm (s : Finset ℕ) : (∏ i ∈ s, mo (2*i+1)) = q^(oddWeight s) := by
    simp [mono_one, oddWeight, Finset.prod_pow_eq_pow_sum]
  rw [pow_two, pprod, show pfactor 1 2 1 = (fun i => 1+mo (2*i+1)) from rfl, tprod_one_add hs]
  rw [Summable.tsum_mul_tsum hs hs]
  · refine tsum_congr fun p => ?_
    rw [hterm,hterm, energy,pow_add]
  · simpa only [hterm, ← pow_add, energy] using energy_summable

abbrev evProd : S := V 2 (pprod (-1) 1 1)
def plusProd : S := evProd * pprod 1 2 1 ^ 2
def minusProd : S := evProd * pprod (-1) 2 1 ^ 2

lemma prod_dup : plusProd * minusProd = (V 2 minusProd)^2 := by
  have h₁ := pprod_pm 2 1
  have h₂ := congrArg (expand (R := K) 2 (by decide)) pprod_split
  change evProd = V 2 (pprod (-1) 2 1 * evProd) at h₂
  rw [vpr] at h₂
  unfold plusProd minusProd
  simp only [vpr, vpw]
  calc
    _ = evProd^2*(pprod 1 2 1 * pprod (-1) 2 1)^2 := by ring
    _ = (V 2 (pprod (-1) 2 1) * V 2 evProd)^2*(V 2 (pprod (-1) 2 1))^2 := by
      rw [h₁]
      conv_lhs => rw [h₂]
    _ = _ := by ring

lemma gauss_mod_seven : minusProd = B := by
  let t := evProd * chargeSeries 0
  have h₁ : plusProd = A*t := by
    rw [plusProd, odd_plus_sq, sum_energy]
    unfold t
    ring
  have h₂ : minusProd = B*t := by
    have h := congrArg fl h₁
    simpa only [plusProd, minusProd, map_mul, map_pow, flip_V2, odd_prod_flip, B, t,
      charge_zero_even] using h
  have ht : t.constantCoeff = 1 := by
    simp [t, charge_zero_const, pprod_const (-1) 1 1]
  have h := prod_dup
  rw [h₁, h₂, vpr, mul_mul_mul_comm, dup_mul] at h
  have hfix : t^2 = V 2 (t^2) := by
    rw [vpw]
    have hn : (V 2 B)^2 ≠ 0 := by
      apply pow_ne_zero
      exact (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [cB])).ne_zero
    apply mul_left_cancel₀ hn
    rw [pow_two t]
    simpa only [mul_pow] using h
  have hs : t^2 = 1 := by
    simpa [ht] using fix_expand2 _ hfix
  have ht1 : t = 1 := by
    have he : (t-1)*(t+1) = 0 := by linear_combination hs
    have hn : t+1 ≠ 0 := by
      intro hzero
      have hh := congrArg (constantCoeff (R := K)) hzero
      simp only [map_add, map_one, map_zero, ht] at hh
      exact (by decide : (1 : K)+1 ≠ 0) hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  simp [h₂, ht1]

def overG : S := Nat.Partition.genFun (fun _ _ => (2 : K))

lemma coeff_overG (n : ℕ) :
    coeff n overG = (OMA.S_arxiv_2603_08510.overpartitionCount n : K) := by
  simp [overG, OMA.S_arxiv_2603_08510.overpartitionCount, Finsupp.prod,
    Multiset.toFinsupp_support]

def localOver (i : ℕ) : S := 1 + ∑' j : ℕ, (2 : K) • q ^ ((i+1)*(j+1))

lemma localOver_mul (i : ℕ) : localOver i * pfactor (-1) 1 1 i = pfactor 1 1 1 i := by
  let f : S := q^(i+1)
  have hc : f.constantCoeff = 0 := by
    simp [f, ← coeff_zero_eq_constantCoeff_apply, coeff_X_pow]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
  have hg := WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
  rw [hs.tsum_eq_zero_add, pow_zero] at hg
  have hf (j : ℕ) : q^((i+1)*(j+1)) = f^(j+1) := by rw [pow_mul]
  have hsm : ∑' j : ℕ, (2 : K) • q^((i+1)*(j+1)) = 2 * ∑' j : ℕ, f^(j+1) := by
    simp_rw [hf, Algebra.smul_def, map_ofNat]
    have hs' : Summable (fun j : ℕ => f^(j+1)) := by
      simpa only [one_smul, hf] using
        (Nat.Partition.summable_genFun_term (R := K) (fun _ _ => (1 : K)) i)
    exact hs'.tsum_mul_left (2 : S)
  unfold localOver pfactor
  rw [hsm]
  simp only [one_mul, mono_one, mo, monomial_eq_C_mul_X_pow, map_neg, map_one,
    neg_mul, one_mul]
  change (1+2*∑' j : ℕ, f^(j+1))*(1+-f) = 1+f
  linear_combination 2*hg

lemma overG_mul_B : overG * B = 1 := by
  have hov : HasProd localOver overG := Nat.Partition.hasProd_genFun (fun _ _ => (2 : K))
  have hp := (hov.mul (pprod_has (-1) 1 1)).congr_fun (fun i => (localOver_mul i).symm)
  have hprod : overG * pprod (-1) 1 1 = pprod 1 1 1 := hp.tprod_eq.symm
  have he : overG * (pprod (-1) 1 1)^2 = evProd := by
    rw [pow_two, ← mul_assoc, hprod]
    exact pprod_pm 1 1
  have hn : evProd ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [pprod_const (-1) 1 1])).ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_one, ← gauss_mod_seven, minusProd]
  calc
    _ = overG * (pprod (-1) 2 1 * evProd)^2 := by ring
    _ = _ := by rw [← pprod_split, he]

/- The four even dissections use the two classical duplication identities.
   See Evidence Press (2026), doi:10.5281/zenodo.23319157, Paper A, §§2–3. -/

@[simp] lemma u1s (d : ℕ) : U d (1:S) = 1 ∨ d = 0 := by
  by_cases hd : d = 0
  · exact Or.inr hd
  · exact Or.inl (by simpa only [vo] using U_V d hd (1:S))

lemma U2_one : U 2 (1:S) = 1 := (u1s 2).resolve_right (by decide)

lemma U_A_pow7 : U 2 (A^7) = V 2 (A^7) := by
  have h := te (A^7)
  rw [map_pow, show fl A = B from rfl] at h
  have hh : A^7 + B^7 = (A+B)^7 := by simp [frob]
  rw [hh,theta_add,mul_pow] at h
  have h2 : (2:S)^7 = 2 := (frob _).trans (V_nat 7 (by decide) 2)
  rw [h2, ← vpw, ← vm 2 2 (by decide) (by decide)] at h
  simpa only [U_V] using congrArg (U 2) (two_cancel h)

def theta8 : S := A^8 - A^4*B^4 + B^8

lemma U_A_pow8 : U 2 (A^8) = theta8 := by
  have h := te (A^8)
  rw [map_pow, show fl A = B from rfl] at h
  have hform : A^8+B^8 = 2 * V 2 theta8 := by
    calc
      _ = (A^2+B^2)^4 - 4*(A*B)^2*(A^2+B^2)^2 + 2*(A*B)^4 := by ring
      _ = _ := by
        rw [dup_add,dup_mul]
        unfold theta8
        simp only [va2,vs,vpr,vpw]
        linear_combination 2*((V 2 A)^8 - (V 2 A)^4*(V 2 B)^4)*c7
  rw [hform] at h
  simpa only [U_V] using congrArg (U 2) (two_cancel h)

lemma over_dissection2 : U 2 overG * B^2 = V 2 A := by
  rw [← umv 2, vpw, ← dup_mul]
  rw [show overG * (A*B) = A * (overG*B) by ring, overG_mul_B, mul_one, U_A]

lemma over_dissection4 : U 2 (U 2 overG) * B^4 = A^3 := by
  rw [← umv 2, vpw, show (V 2 B)^4 = (A*B)^2 by rw [dup_mul]; ring]
  rw [show U 2 overG * (A*B)^2 = A^2 * (U 2 overG * B^2) by ring,
    over_dissection2, umv 2]
  simpa only [pow_two, U_AA] using (show (A*A)*A = A^3 by ring)

lemma over_dissection8 : U 2 (U 2 (U 2 overG)) * B^8 = V 2 (A^7) := by
  rw [← umv 2, vpw,
    show (V 2 B)^8 = (A*B)^4 by rw [dup_mul]; ring]
  rw [show U 2 (U 2 overG) * (A*B)^4 = A^4 * (U 2 (U 2 overG) * B^4) by ring,
    over_dissection4, ← pow_add, U_A_pow7]

lemma over_dissection16 : U 16 overG * B^16 = theta8 * A^7 := by
  have h : U 2 (U 2 (U 2 (U 2 overG))) * B^16 = theta8 * A^7 := by
    rw [← umv 2, vpw,
      show (V 2 B)^16 = (A*B)^8 by rw [dup_mul]; ring]
    rw [show U 2 (U 2 (U 2 overG)) * (A*B)^8 =
      A^8 * (U 2 (U 2 (U 2 overG)) * B^8) by ring,
      over_dissection8, umv 2, U_A_pow8]
  simpa only [U_U] using h

lemma rationalize8 : B^3*(A^3*(V 2 A)^6*(V 4 A)^12) = (V 8 B)^24 := by
  have h₂ : V 2 A*V 2 B = (V 4 B)^2 := by
    have h := congrArg (expand (R := K) 2 (by decide)) dup_mul
    change V 2 (A*B) = V 2 ((V 2 B)^2) at h
    simpa only [vpr,vpw,vm] using h
  have h₄ : V 4 A*V 4 B = (V 8 B)^2 := by
    have h := congrArg (expand (R := K) 4 (by decide)) dup_mul
    change V 4 (A*B) = V 4 ((V 2 B)^2) at h
    simpa only [vpr,vpw,vm] using h
  calc
    _ = (A*B)^3*(V 2 A)^6*(V 4 A)^12 := by ring
    _ = (V 2 A*V 2 B)^6*(V 4 A)^12 := by rw [dup_mul]; ring
    _ = (V 4 A*V 4 B)^12 := by rw [h₂]; ring
    _ = _ := by rw [h₄]; ring

def numerator : S := theta8 * B^5 * (A^4*(V 2 A)^6*(V 4 A)^12)^7

lemma over_numer : U 16 overG * (V 8 B)^168 = numerator := by
  have hr := congrArg (· ^ (7 : ℕ)) rationalize8
  have hr' : (V 8 B)^168 = (B^3*(A^3*(V 2 A)^6*(V 4 A)^12))^7 := by
    simpa only [← pow_mul] using hr.symm
  rw [hr']
  calc
    _ = (U 16 overG * B^16) * B^5 * (A^3*(V 2 A)^6*(V 4 A)^12)^7 := by ring
    _ = _ := by rw [over_dissection16]; unfold numerator; ring

lemma over_numer_exp : U 16 overG = numerator * V 56 (overG^24) := by
  have hpow : (V 8 B)^168 = V 56 (B^24) := by
    rw [show (168:ℕ)=24*7 by decide, pow_mul, frob, ← vpw, vm]
  have hinv : V 56 (B^24)*V 56 (overG^24) = 1 := by
    rw [← vpr, ← mul_pow, mul_comm B overG, overG_mul_B, one_pow, vo]
  rw [← over_numer, hpow, mul_assoc, hinv, mul_one]

/- Residue sections in the exponent, and theta coordinates for those sections. -/

def Grade (r : ℕ) (f : S) : Prop := ∀ n : ℕ, n % 8 ≠ r → coeff n f = 0
def proj (r : ℕ) (f : S) : S := PowerSeries.mk (fun n => if n % 8 = r then coeff n f else 0)

@[simp] lemma coeff_proj (r : ℕ) (f : S) (n : ℕ) :
    coeff n (proj r f) = if n % 8 = r then coeff n f else 0 := coeff_mk _ _

lemma proj_add (r : ℕ) (f g : S) : proj r (f+g) = proj r f + proj r g := by
  ext n
  by_cases h : n % 8 = r <;> simp [h]

lemma proj_grade (r s : ℕ) (f : S) (h : Grade s f) :
    proj r f = if r=s then f else 0 := by
  ext n
  by_cases hr : r = s
  · subst s
    by_cases hn : n % 8 = r
    · simp [hn]
    · simp [hn,h n hn]
  · by_cases hn : n % 8 = r
    · simp [hr,hn,h n (by omega)]
    · simp [hr,hn]

lemma grade_iff_proj (r : ℕ) (f : S) : Grade r f ↔ proj r f = f := by
  refine ⟨fun h => by simp [proj_grade r r f h], ?_⟩
  intro h n hn
  have hc := congrArg (coeff n) h
  simpa [hn] using hc.symm

lemma proj_mul (r s : ℕ) (hr : r < 8) (hs : s < 8) {f g : S} (hf : Grade r f) :
    proj ((r+s)%8) (f*g) = f*proj s g := by
  ext n
  rw [coeff_proj]
  simp only [coeff_mul]
  classical
  by_cases hn : n % 8 = (r+s)%8
  · rw [if_pos hn]
    apply Finset.sum_congr rfl
    intro p hp
    rw [coeff_proj]
    by_cases h : p.1%8 = r
    · have hh := HasAntidiagonal.mem_antidiagonal.mp hp
      have he : n%8 = (r+p.2%8)%8 := by rw [← hh, Nat.add_mod, h]
      have h₂ : p.2%8 = s := by omega
      simp [h₂]
    · rw [hf _ h, zero_mul, zero_mul]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [coeff_proj]
    by_cases h : p.1%8 = r
    · have hh := HasAntidiagonal.mem_antidiagonal.mp hp
      have he : n%8 = (r+p.2%8)%8 := by rw [← hh, Nat.add_mod, h]
      have h₂ : p.2%8 ≠ s := by omega
      simp [h₂]
    · simp [hf _ h]

lemma grade_add {r : ℕ} {f g : S} (hf : Grade r f) (hg : Grade r g) : Grade r (f+g) := by
  intro n hn
  rw [map_add,hf n hn,hg n hn,add_zero]

lemma grade_C (a : K) : Grade 0 (C a) := by
  intro n hn
  have h : n ≠ 0 := by omega
  simp [coeff_C,h]

lemma grade_mul {r s : ℕ} (hr : r<8) (hs : s<8) {f g : S}
    (hf : Grade r f) (hg : Grade s g) : Grade ((r+s)%8) (f*g) := by
  rw [grade_iff_proj,proj_mul r s hr hs hf,(grade_iff_proj s g).mp hg]

lemma grade_mul0 {f g : S} (hf : Grade 0 f) (hg : Grade 0 g) : Grade 0 (f*g) :=
  grade_mul (by decide) (by decide) hf hg

lemma grade_pow0 {f : S} (h : Grade 0 f) (n : ℕ) : Grade 0 (f^n) := by
  induction n with
  | zero => simpa using grade_C (1:K)
  | succ n ih => rw [pow_succ]; exact grade_mul0 ih h

lemma grade_V (d r : ℕ) (hd : d ≠ 0) {f : S} (hf : Grade r f) :
    Grade ((d*r)%8) (V d f hd) := by
  intro n hn
  rw [cv]
  by_cases he : d ∣ n
  · obtain ⟨j,rfl⟩ := he
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    apply hf
    intro h
    apply hn
    have hm : j ≡ r [MOD 8] := by
      change j%8 = r%8
      rw [← h,Nat.mod_mod]
    exact hm.mul_left d
  · simp [he]

lemma grade_V0 (d : ℕ) (hd : d ≠ 0) (hm : 8 ∣ d) (f : S) : Grade 0 (V d f hd) := by
  intro n hn
  rw [cv,if_neg]
  intro he
  exact hn (Nat.dvd_iff_mod_eq_zero.mp (hm.trans he))

lemma V_inv (d : ℕ) (hd : d ≠ 0) (f : S) (hf : f.constantCoeff ≠ 0) :
    (V d f hd)⁻¹ = V d (f⁻¹) hd := by
  have hh : (V d f hd).constantCoeff ≠ 0 := by simpa using hf
  apply mul_left_cancel₀ (PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hh)).ne_zero
  rw [PowerSeries.mul_inv_cancel _ hh, ← vpr, PowerSeries.mul_inv_cancel _ hf, vo]

def x : S := V 16 A
def u : S := V 8 A
def z : S := V 8 B
def w : S := A - V 4 A
def v : S := V 2 w
def y : S := V 4 w

lemma x_c : x.constantCoeff = 1 := by simp [x,cA]
lemma x_inv : x * x⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [x_c])
lemma x_ne : x ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [x_c])).ne_zero

lemma y_eq : y = V 4 A - x := by simp only [y,w,vs,vm,x]
lemma v_eq : v = V 2 A - u := by simp only [v,w,vs,vm,u]

lemma w_quad : w^2 = 2*u*v := by simpa only [w,v,u,vs,vm] using odd_sq2

lemma v_quad : v^2 = 2*x*y := by
  have he : V 2 u = x := vm 2 8 (by decide) (by decide) A
  have he' : V 2 v = y := vm 2 2 (by decide) (by decide) w
  have hh := congrArg (expand (R := K) 2 (by decide)) w_quad
  change V 2 (w^2) = V 2 (2*u*v) at hh
  rw [vpw,vpr,vpr,show V 2 (2:S) = 2 from V_nat 2 (by decide) 2,he,he'] at hh
  exact hh

lemma trans_four : V 4 B = x-y := by
  have h := congrArg (expand (R := K) 4 (by decide)) theta_add
  change V 4 (A+B) = V 4 (2*V 4 A) at h
  simp only [va2,vpr,show V 4 (2:S) = 2 from V_nat 4 (by decide) 2,vm] at h
  rw [y_eq]
  unfold x
  linear_combination h

lemma u_quad : u^2 = x^2+y^2 := by
  have h := congrArg (expand (R := K) 4 (by decide)) dup_add
  change V 4 (A^2+B^2) = V 4 (2*(V 2 A)^2) at h
  simp only [va2,vpr,vpw,show V 4 (2:S) = 2 from V_nat 4 (by decide) 2,vm] at h
  rw [trans_four, show V 4 A = x+y by rw [y_eq]; ring] at h
  change (x+y)^2+(x-y)^2 = 2*u^2 at h
  apply two_cancel
  linear_combination -h

lemma z_quad : z^2 = x^2-y^2 := by
  have h := congrArg (expand (R := K) 4 (by decide)) dup_mul
  change V 4 (A*B) = V 4 ((V 2 B)^2) at h
  simp only [vpr,vpw,vm] at h
  rw [trans_four, show V 4 A = x+y by rw [y_eq]; ring] at h
  change (x+y)*(x-y) = z^2 at h
  linear_combination -h

def aa : S := y*x⁻¹
def bb : S := u*x⁻¹
def cc : S := v*x⁻¹
def dd : S := w*x⁻¹
def h : S := aa^2

lemma xtimes (f : S) : x*(f*x⁻¹) = f := by rw [mul_left_comm, x_inv, mul_one]

lemma aa_x : x*aa = y := xtimes _
lemma bb_x : x*bb = u := xtimes _
lemma cc_x : x*cc = v := xtimes _
lemma dd_x : x*dd = w := xtimes _

lemma u_coord : u^2 = x^2*(1+h) := by
  have hh : x^2*h = y^2 := by rw [h, ← mul_pow, aa_x]
  linear_combination u_quad - hh

lemma z_coord : z^2 = x^2*(1-h) := by
  have hh : x^2*h = y^2 := by rw [h, ← mul_pow, aa_x]
  linear_combination z_quad + hh

lemma bb_quad : bb^2 = 1+h := by
  apply mul_left_cancel₀ (pow_ne_zero 2 x_ne)
  rw [← mul_pow,bb_x,u_coord]

lemma cc_quad : cc^2 = 2*aa := by
  apply mul_left_cancel₀ (pow_ne_zero 2 x_ne)
  rw [← mul_pow,cc_x,v_quad, ← aa_x]
  ring

lemma dd_quad : dd^2 = 2*bb*cc := by
  apply mul_left_cancel₀ (pow_ne_zero 2 x_ne)
  rw [← mul_pow,dd_x,w_quad, ← bb_x, ← cc_x]
  ring

lemma grd_x : Grade 0 x := grade_V0 16 (by decide) (by decide) _
lemma grd_u : Grade 0 u := grade_V0 8 (by decide) (by decide) _
lemma grd_xinv : Grade 0 (x⁻¹) := by
  unfold x
  rw [V_inv 16 (by decide) A (by simp [cA])]
  exact grade_V0 16 (by decide) (by decide) _

lemma odd_sq_mod8 (j : ℤ) (hj : ¬ 2 ∣ sq j) : sq j % 8 = 1 := by
  have hh : (j.natAbs % 8)^2 % 8 = 1 := by
    have hnot : j.natAbs % 8 % 2 ≠ 0 := by
      intro hc
      have habs : 2 ∣ j.natAbs := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      exact hj (dvd_pow habs (by decide))
    have hb := Nat.mod_lt j.natAbs (by decide : 0 < 8)
    interval_cases hh : j.natAbs % 8 <;> simp_all
  unfold sq at *
  rwa [Nat.pow_mod]

lemma grd_w : Grade 1 w := by
  intro n hn
  by_cases he : 2 ∣ n
  · obtain ⟨j,rfl⟩ := he
    have hh : coeff (2*j) A = coeff (2*j) (V 4 A) := by
      have h := congrArg (expand (R := K) 2 (by decide)) U_A
      change V 2 (U 2 A) = V 2 (V 2 A) at h
      rw [vm] at h
      simpa only [coeff_expand_mul,cu] using congrArg (coeff (2*j)) h
    simp [w,hh]
  · have h4 : ¬4 ∣ n := fun hh => he ((by decide : 2 ∣ 4).trans hh)
    rw [w,map_sub,cv,if_neg h4,sub_zero,A,cth]
    trans (∑' _ : ℤ, (0 : K))
    · refine tsum_congr fun j => ?_
      have hne : n ≠ sq j := fun hh => by
        subst n
        exact hn (odd_sq_mod8 j he)
      simp [hne]
    · simp

lemma grd_v : Grade 2 v := grade_V 2 1 (by decide) grd_w
lemma grd_y : Grade 4 y := grade_V 4 1 (by decide) grd_w
lemma grd_aa : Grade 4 aa := by exact grade_mul (r:=4) (s:=0) (by decide) (by decide) grd_y grd_xinv
lemma grd_bb : Grade 0 bb := grade_mul0 grd_u grd_xinv
lemma grd_cc : Grade 2 cc := by exact grade_mul (r:=2) (s:=0) (by decide) (by decide) grd_v grd_xinv
lemma grd_dd : Grade 1 dd := by exact grade_mul (r:=1) (s:=0) (by decide) (by decide) grd_w grd_xinv
lemma grd_h : Grade 0 h := by
  rw [h,pow_two]
  exact grade_mul (r:=4) (s:=4) (by decide) (by decide) grd_aa grd_aa


/- Small exact polynomial computations. Lists give coefficients in increasing
   degree. The nested pairs implement adjoining the four indicated square roots. -/
namespace Cert

abbrev P := List K

def pval (z : S) : P → S
  | [] => 0
  | c :: p => C c + z * pval z p

def padd : P → P → P
  | [], b => b
  | a, [] => a
  | c::a, d::b => (c+d)::padd a b

def pneg (p : P) : P := p.map Neg.neg
def pscale (c : K) (p : P) : P := if c=0 then [] else p.map (c*·)
def pshift (p : P) : P := if p.isEmpty then [] else 0::p

def pmul : P → P → P
  | [], _ => []
  | c::p, s => padd (pscale c s) (pshift (pmul p s))

@[simp] lemma pval_add (z : S) (p s : P) :
    pval z (padd p s) = pval z p + pval z s := by
  induction p generalizing s with
  | nil => simp [padd,pval]
  | cons c p ih =>
    cases s with
    | nil => simp [padd,pval]
    | cons d s =>
      simp only [padd,pval,map_add,ih]
      ring

@[simp] lemma pval_neg (z : S) (p : P) : pval z (pneg p) = -pval z p := by
  induction p with
  | nil => simp [pneg,pval]
  | cons c p ih =>
    simp only [pneg,List.map_cons,pval,map_neg] at ih ⊢
    rw [ih]
    ring

@[simp] lemma pval_scale (z : S) (c : K) (p : P) :
    pval z (pscale c p) = C c * pval z p := by
  by_cases hc : c = 0
  · simp [pscale,hc,pval]
  · induction p with
    | nil => simp [pscale,hc,pval]
    | cons d p ih =>
      simp only [pscale,if_neg hc,List.map_cons,pval,map_mul] at ih ⊢
      rw [ih]
      ring

@[simp] lemma pval_shift (z : S) (p : P) : pval z (pshift p) = z * pval z p := by
  cases p <;> simp [pshift,pval]

@[simp] lemma pval_mul (z : S) (p s : P) : pval z (pmul p s) = pval z p * pval z s := by
  induction p with
  | nil => simp [pmul,pval]
  | cons c p ih => simp only [pmul,pval_add,pval_scale,pval_shift,pval,ih]; ring

lemma pval_zero_of_all (p : P) (h : p.all (· == 0) = true) (z : S) :
    pval z p = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [pval,h.1,ih h.2]

def pidx (i : ℕ) : P → P
  | [] => []
  | c::p => ((i : K)*c)::pidx (i+1) p

def pder : P → P
  | [] => []
  | _::p => pidx 1 p

lemma pval_idx (z : S) (p : P) (i : ℕ) :
    pval z (pidx i p) = (i : S)*pval z p + z*pval z (pder p) := by
  induction p generalizing i with
  | nil => simp [pidx,pval,pder]
  | cons c p ih =>
    simp only [pidx,pval,pder,map_mul, map_natCast,ih,Nat.cast_succ]
    ring

lemma D_C (c : K) : D (C c) = 0 := D.map_algebraMap c

lemma D_pval (z : S) (p : P) : D (pval z p) = D z * pval z (pder p) := by
  induction p with
  | nil => simp [pval,pder]
  | cons c p ih =>
    simp only [pval,pder,map_add,D_C,zero_add,dm,ih,pval_idx,Nat.cast_one]
    ring

structure Ops (T : Type) where
  zero : T
  one : T
  add : T → T → T
  neg : T → T
  mul : T → T → T

def Ops.sub {T : Type} (o : Ops T) (s t : T) : T := o.add s (o.neg t)

def Ops.pow {T : Type} (o : Ops T) (s : T) : ℕ → T
  | 0 => o.one
  | n+1 => o.mul (o.pow s n) s

structure Good {T : Type} (o : Ops T) (f : T → S) : Prop where
  zero : f o.zero = 0
  one : f o.one = 1
  add : ∀ p r, f (o.add p r) = f p + f r
  neg : ∀ p, f (o.neg p) = -f p
  mul : ∀ p r, f (o.mul p r) = f p * f r

lemma Good.sub {T : Type} {o : Ops T} {f : T → S} (h : Good o f) (p r : T) :
    f (o.sub p r) = f p - f r := by simp [Ops.sub,h.add,h.neg,sub_eq_add_neg]

lemma Good.pow {T : Type} {o : Ops T} {f : T → S} (h : Good o f) (p : T) (n : ℕ) :
    f (o.pow p n) = (f p)^n := by
  induction n with
  | zero => simpa [Ops.pow] using h.one
  | succ n ih => simp [Ops.pow,h.mul,ih,pow_succ]

def base : Ops P := ⟨[],[1],padd,pneg,pmul⟩

lemma base_good (z : S) : Good base (pval z) where
  zero := rfl
  one := by simp [base,pval]
  add := pval_add z
  neg := pval_neg z
  mul := pval_mul z

def quad {T : Type} (o : Ops T) (u : T) : Ops (T × T) where
  zero := (o.zero,o.zero)
  one := (o.one,o.zero)
  add p r := (o.add p.1 r.1, o.add p.2 r.2)
  neg p := (o.neg p.1,o.neg p.2)
  mul p r := (o.add (o.mul p.1 r.1) (o.mul u (o.mul p.2 r.2)),
    o.add (o.mul p.1 r.2) (o.mul p.2 r.1))

def liftQ {T : Type} (o : Ops T) (p : T) : T × T := (p,o.zero)
def rootQ {T : Type} (o : Ops T) : T × T := (o.zero,o.one)
def qval {T : Type} (f : T → S) (w : S) (p : T × T) := f p.1 + w * f p.2

lemma qval_lift {T : Type} (o : Ops T) {f : T → S} (h : Good o f) (w : S) (p : T) :
    qval f w (liftQ o p) = f p := by simp [qval,liftQ,h.zero]

lemma qval_root {T : Type} (o : Ops T) {f : T → S} (h : Good o f) (w : S) :
    qval f w (rootQ o) = w := by simp [qval,rootQ,h.zero,h.one]

lemma quad_good {T : Type} {o : Ops T} {f : T → S} (h : Good o f) (u : T) (w : S)
    (hw : w^2 = f u) : Good (quad o u) (qval f w) where
  zero := by simp [quad,qval,h.zero]
  one := by simp [quad,qval,h.zero,h.one]
  add p r := by simp only [quad,qval,h.add]; ring
  neg p := by simp only [quad,qval,h.neg]; ring
  mul p r := by simp only [quad,qval,h.add,h.mul,← hw]; ring

def pFrob : P → P
  | [] => []
  | a::p => a::0::0::0::0::0::0::pFrob p

lemma frob_add (a b : S) : (a+b)^7 = a^7+b^7 := by simp only [frob,va2]

lemma pval_frob (h : S) (p : P) : pval h (pFrob p) = (pval h p)^7 := by
  induction p with
  | nil => simp [pFrob,pval]
  | cons a p ih =>
    simp only [pFrob,pval,map_zero,zero_add,ih]
    rw [frob_add, mul_pow, ← map_pow]
    have ha : a^7 = a := ZMod.pow_card a
    rw [ha]
    ring

def qFrob {T : Type} (o : Ops T) (u : T) (f : T→T) (p : T×T) : T×T :=
  (f p.1, o.mul (o.pow u 3) (f p.2))

lemma qval_frob {T : Type} {o : Ops T} {e : T→S} (he : Good o e) (u : T) (w : S)
    (hw : w^2 = e u) (f : T→T) (hf : ∀ p, e (f p) = (e p)^7) (p : T×T) :
    qval e w (qFrob o u f p) = (qval e w p)^7 := by
  simp only [qval,qFrob,he.mul,he.pow,← hw,hf,frob_add,mul_pow]
  ring

def ua : P := [0,1]
def oa := quad base ua
def ub := liftQ base [1,1]
def ob := quad oa ub
def uc := ob.add (liftQ oa (rootQ base)) (liftQ oa (rootQ base))
def oc := quad ob uc
def ud := oc.mul (oc.add (liftQ ob (rootQ oa)) (liftQ ob (rootQ oa))) (rootQ ob)
def od := quad oc ud

def fa := qFrob base ua pFrob
def fb := qFrob oa ub fa
def fc := qFrob ob uc fb
def fd := qFrob oc ud fc

def va := liftQ oc (liftQ ob (liftQ oa (rootQ base)))
def vb := liftQ oc (liftQ ob (rootQ oa))
def vc := liftQ oc (rootQ ob)
def vd := rootQ oc

/-- The normalized numerator obtained by four even dissections of the
    overpartition series, with the denominator moved to powers of q^56. -/
def numForm {T : Type} (o : Ops T) (fr : T→T) (a b c d : T) : T :=
  let s := o.add o.one a
  let aa := o.add s d
  let bb := o.sub s d
  let cc := o.add b c
  let ff := o.add (o.sub (o.mul (fr aa) aa) (o.mul (o.pow aa 4) (o.pow bb 4)))
    (o.mul (fr bb) bb)
  o.mul (o.mul ff (o.pow bb 5))
    (fr (o.mul (o.mul (o.pow aa 4) (o.pow cc 6)) (o.mul (fr s) (o.pow s 5))))

abbrev Q1 := P × P
abbrev Q2 := Q1 × Q1
abbrev Q3 := Q2 × Q2
abbrev Q4 := Q3 × Q3

def ns : Q4 := (((([1], [1]), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))
lemma ck_ns : od.add od.one va = ns := by rfl

def na : Q4 := (((([1], [1]), ([], [])), (([], []), ([], []))), ((([1], []), ([], [])), (([], []), ([], []))))
lemma ck_na : od.add ns vd = na := by rfl

def nb : Q4 := (((([1], [1]), ([], [])), (([], []), ([], []))), ((([6], []), ([], [])), (([], []), ([], []))))
lemma ck_nb : od.sub ns vd = nb := by rfl

def nc : Q4 := (((([], []), ([1], [])), (([1], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))
lemma ck_nc : od.add vb vc = nc := by rfl

def naf : Q4 := (((([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], [2, 2, 0, 0, 0, 0, 0, 0]))))
lemma ck_naf : fd na = naf := by rfl

def nbf : Q4 := (((([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], [5, 5, 0, 0, 0, 0, 0, 0]))))
lemma ck_nbf : fd nb = nbf := by rfl

def nap : Q4 := (((([1, 6, 1], [5, 5]), ([], [])), (([], []), ([5, 5], [3]))), ((([4, 5], [5, 4]), ([], [])), (([], []), ([1], [1]))))
lemma ck_nap : od.pow na 4 = nap := by rfl

def nbp : Q4 := (((([1, 6, 1], [5, 5]), ([], [])), (([], []), ([5, 5], [3]))), ((([3, 2], [2, 3]), ([], [])), (([], []), ([6], [6]))))
lemma ck_nbp : od.pow nb 4 = nbp := by rfl

def na8 : Q4 := (((([1, 1, 2, 1, 1], [1, 0, 0, 1]), ([], [])), (([], []), ([], []))), ((([1], [0, 0, 0, 1]), ([], [])), (([], []), ([0, 2, 2], [2, 2]))))
lemma ck_na8 : od.mul naf na = na8 := by rfl

def nb8 : Q4 := (((([1, 1, 2, 1, 1], [1, 0, 0, 1]), ([], [])), (([], []), ([], []))), ((([6], [0, 0, 0, 6]), ([], [])), (([], []), ([0, 5, 5], [5, 5]))))
lemma ck_nb8 : od.mul nbf nb = nb8 := by rfl

def nab4 : Q4 := (((([1, 4, 1, 4, 1], [0, 0, 0, 0]), ([], [])), (([], []), ([6, 4, 4, 6], [0, 6, 0]))), ((([0, 0, 0, 0], [0, 0, 0, 0]), ([], [])), (([], []), ([0, 0, 0], [0, 0, 0]))))
lemma ck_nab4 : od.mul nap nbp = nab4 := by rfl

def nff0 : Q4 := (((([0, 4, 1, 4, 0], [1, 0, 0, 1]), ([], [])), (([], []), ([1, 3, 3, 1], [0, 1, 0]))), ((([1, 0, 0, 0], [0, 0, 0, 1]), ([], [])), (([], []), ([0, 2, 2], [2, 2, 0]))))
lemma ck_nff0 : od.sub na8 nab4 = nff0 := by rfl

def nff : Q4 := (((([1, 5, 3, 5, 1], [2, 0, 0, 2]), ([], [])), (([], []), ([1, 3, 3, 1], [0, 1, 0]))), ((([0, 0, 0, 0], [0, 0, 0, 0]), ([], [])), (([], []), ([0, 0, 0], [0, 0, 0]))))
lemma ck_nff : od.add nff0 nb8 = nff := by rfl

def nb5 : Q4 := (((([1, 1, 3], [3, 1, 1]), ([], [])), (([], []), ([6, 4], [4, 6]))), ((([2, 5, 2], [0, 0]), ([], [])), (([], []), ([1, 1], [2]))))
lemma ck_nb5 : od.pow nb 5 = nb5 := by rfl

def nlo : Q4 := (((([1, 6, 6, 1, 0, 4, 3], [3, 4, 0, 1, 6, 6, 1]), ([], [])), (([], []), ([0, 4, 6, 0, 3, 5], [5, 3, 0, 6, 4, 0]))), ((([2, 5, 2, 0, 2, 5, 2], [6, 6, 0, 0, 6, 6]), ([], [])), (([], []), ([3, 0, 3, 3, 0, 3], [4, 0, 4, 0, 4]))))
lemma ck_nlo : od.mul nff nb5 = nlo := by rfl

def nc6 : Q4 := (((([1, 0, 0, 1], [2, 5, 2]), ([], [])), (([], []), ([6, 1, 6], [5, 5]))), ((([], []), ([], [])), (([], []), ([], []))))
lemma ck_nc6 : od.pow nc 6 = nc6 := by rfl

def nsf : Q4 := (((([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))
lemma ck_nsf : fd ns = nsf := by rfl

def nsp : Q4 := (((([1, 3, 5], [5, 3, 1]), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))
lemma ck_nsp : od.pow ns 5 = nsp := by rfl

def ns12 : Q4 := (((([1, 3, 5, 0, 5, 3, 1], [5, 3, 1, 1, 3, 5]), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))
lemma ck_ns12 : od.mul nsf nsp = ns12 := by rfl

def nh0 : Q4 := (((([1, 4, 4, 4, 4, 1], [4, 0, 3, 0, 4]), ([], [])), (([], []), ([4, 3, 6, 3, 4], [6, 0, 0, 6]))), ((([4, 2, 4, 2, 4], [4, 2, 4, 2, 4]), ([], [])), (([], []), ([4, 5, 2, 4], [4, 2, 5, 4]))))
lemma ck_nh0 : od.mul nap nc6 = nh0 := by rfl

def nh : Q4 := (((([1, 6, 5, 6, 5, 0, 0, 5, 6, 5, 6, 1], [2, 0, 0, 4, 5, 3, 5, 4, 0, 0, 2]), ([], [])), (([], []), ([4, 3, 4, 0, 1, 6, 1, 0, 4, 3, 4], [5, 3, 3, 4, 0, 0, 4, 3, 3, 5]))), ((([4, 6, 3, 5, 1, 4, 3, 3, 4, 1, 3], [3, 1, 4, 3, 3, 4, 1, 5, 3, 6, 4]), ([], [])), (([], []), ([4, 2, 3, 0, 6, 4, 1, 4, 2, 3], [3, 2, 4, 1, 4, 6, 0, 3, 2, 4]))))
lemma ck_nh : od.mul nh0 ns12 = nh := by rfl

def nhf : Q4 := (((([1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([0, 0, 0, 0, 0, 5, 1, 1, 5, 0, 0, 0, 3, 2, 2, 3, 0, 0, 0, 3, 2, 2, 3, 0, 0, 0, 4, 5, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 4, 0, 0, 0, 3, 2, 2, 3, 0, 0, 0, 3, 2, 2, 3, 0, 0, 0, 5, 1, 1, 5, 0, 0, 0, 0, 0, 0], [0, 4, 5, 5, 4, 0, 0, 0, 3, 2, 2, 3, 0, 0, 0, 4, 5, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 6, 4, 4, 6, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 4, 0, 0, 0, 3, 2, 2, 3, 0, 0, 0, 4, 5, 5, 4, 0, 0, 0, 0, 0, 0]))), ((([0, 0, 0, 0, 0, 0, 5, 4, 1, 1, 4, 5, 0, 1, 5, 3, 3, 5, 1, 0, 2, 3, 6, 6, 3, 2, 0, 4, 6, 5, 5, 6, 4, 0, 2, 3, 6, 6, 3, 2, 0, 3, 1, 2, 2, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1, 1, 4, 5, 0, 1, 5, 3, 3, 5, 1, 0, 2, 3, 6, 6, 3, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 3, 6, 6, 3, 2, 0, 1, 5, 3, 3, 5, 1, 0, 5, 4, 1, 1, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 2, 1, 3, 0, 2, 3, 6, 6, 3, 2, 0, 4, 6, 5, 5, 6, 4, 0, 2, 3, 6, 6, 3, 2, 0, 1, 5, 3, 3, 5, 1, 0, 5, 4, 1, 1, 4, 5, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0]))))
lemma ck_nhf : fd nh = nhf := by rfl

def normalForm : Q4 := (((([1, 0, 0, 1, 5, 2, 6, 0, 1, 0, 1, 5, 0, 6, 6, 0, 4, 2, 4, 4, 6, 0, 1, 3, 5, 3, 1, 3, 2, 0, 0, 0, 4, 6, 2, 2, 4, 2, 3, 3, 5, 6, 1, 5, 1, 3, 3, 4, 1, 5, 3, 4, 1, 1, 3, 0, 2, 3, 3, 5, 3, 4, 4, 4, 1, 1, 6, 2, 1, 4, 3, 1, 1, 4, 2, 5, 1, 2, 2, 2, 4, 0, 0, 3, 0, 0, 0, 0, 0, 0], [3, 0, 0, 4, 2, 2, 2, 1, 5, 2, 4, 1, 1, 3, 4, 1, 2, 6, 1, 1, 4, 4, 4, 3, 5, 3, 3, 2, 0, 3, 1, 1, 4, 3, 5, 1, 4, 3, 3, 1, 5, 1, 6, 5, 3, 3, 2, 4, 2, 2, 6, 4, 0, 0, 0, 2, 3, 1, 3, 5, 3, 1, 0, 6, 4, 4, 2, 4, 0, 6, 6, 0, 5, 1, 0, 1, 0, 6, 2, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([0, 2, 0, 2, 4, 5, 1, 4, 3, 6, 0, 2, 5, 3, 4, 4, 4, 5, 5, 6, 5, 0, 4, 1, 3, 4, 4, 1, 5, 3, 3, 4, 4, 0, 2, 3, 1, 3, 5, 2, 1, 3, 1, 1, 5, 4, 2, 0, 4, 4, 1, 6, 5, 1, 0, 6, 2, 0, 5, 4, 5, 4, 1, 1, 4, 4, 5, 3, 3, 0, 3, 4, 2, 6, 1, 2, 2, 1, 1, 3, 6, 2, 5, 0, 0, 0, 0, 0, 0], [5, 2, 6, 3, 1, 1, 2, 2, 1, 6, 2, 4, 3, 0, 3, 3, 5, 4, 4, 1, 1, 4, 5, 4, 5, 0, 2, 6, 0, 1, 5, 6, 1, 4, 4, 0, 2, 4, 5, 1, 1, 3, 1, 2, 5, 3, 1, 3, 2, 0, 4, 4, 3, 3, 5, 1, 4, 4, 3, 1, 4, 0, 5, 6, 5, 5, 4, 4, 4, 3, 5, 2, 0, 6, 3, 4, 1, 5, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0]))), ((([2, 5, 6, 4, 0, 5, 1, 4, 2, 0, 1, 1, 5, 0, 0, 1, 2, 6, 1, 3, 6, 4, 6, 5, 4, 0, 4, 0, 3, 2, 1, 3, 3, 1, 1, 2, 4, 5, 3, 4, 4, 5, 5, 4, 4, 3, 5, 4, 2, 1, 1, 3, 3, 1, 2, 3, 0, 4, 0, 4, 5, 6, 4, 6, 3, 1, 6, 2, 1, 0, 0, 5, 1, 1, 0, 2, 4, 1, 5, 0, 4, 6, 5, 2, 0, 0, 0, 0, 0, 0], [6, 2, 4, 1, 0, 4, 0, 3, 1, 4, 3, 2, 1, 4, 5, 0, 2, 3, 4, 6, 6, 4, 2, 6, 6, 5, 6, 0, 4, 0, 3, 0, 4, 1, 5, 6, 4, 4, 6, 4, 3, 5, 3, 4, 6, 4, 4, 6, 5, 1, 4, 0, 3, 0, 4, 0, 6, 5, 6, 6, 2, 4, 6, 6, 4, 3, 2, 0, 5, 4, 1, 2, 3, 4, 1, 3, 0, 4, 0, 1, 4, 2, 6, 0, 0, 0, 0, 0, 0]), ([], [])), (([], []), ([3, 3, 6, 1, 5, 1, 3, 0, 3, 0, 5, 2, 1, 3, 3, 6, 6, 5, 2, 2, 0, 0, 4, 5, 5, 0, 6, 2, 0, 3, 2, 1, 0, 3, 4, 0, 6, 0, 6, 1, 2, 4, 2, 1, 6, 0, 6, 0, 4, 3, 0, 1, 2, 3, 0, 2, 6, 0, 5, 5, 4, 0, 0, 2, 2, 5, 6, 6, 3, 3, 1, 2, 5, 0, 3, 0, 3, 1, 5, 1, 6, 3, 3, 0, 0, 0, 0, 0, 0], [5, 1, 4, 1, 6, 1, 6, 6, 6, 6, 6, 4, 1, 5, 2, 1, 2, 1, 6, 1, 6, 2, 1, 5, 0, 4, 1, 2, 2, 0, 1, 5, 5, 5, 3, 6, 1, 3, 5, 1, 4, 4, 1, 5, 3, 1, 6, 3, 5, 5, 5, 1, 0, 2, 2, 1, 4, 0, 5, 1, 2, 6, 1, 6, 1, 2, 1, 2, 5, 1, 4, 6, 6, 6, 6, 6, 1, 6, 1, 4, 1, 5, 0, 0, 0, 0, 0, 0]))))
lemma ck_normalForm : od.mul nlo nhf = normalForm := by rfl

lemma normalForm_eq : numForm od fd va vb vc vd = normalForm := by
  dsimp only [numForm]
  rw [ck_ns, ck_na, ck_nb, ck_nc, ck_naf,
    ck_nbf, ck_nap, ck_nbp, ck_na8, ck_nb8,
    ck_nab4, ck_nff0, ck_nff, ck_nb5, ck_nlo,
    ck_nc6, ck_nsf, ck_nsp, ck_ns12, ck_nh0,
    ck_nh, ck_nhf, ck_normalForm]

def polyR0 : P := normalForm.2.2.1.1
def polyR : P := normalForm.2.2.2.1
def rCoeffs : P := [3, 3, 6, 1, 5, 1, 3, 0, 3, 0, 5, 2, 1, 3, 3, 6, 6, 5, 2, 2, 0, 0, 4, 5, 5, 0, 6, 2, 0, 3, 2, 1, 0, 3, 4, 0, 6, 0, 6, 1, 2, 4, 2, 1, 6, 0, 6, 0, 4, 3, 0, 1, 2, 3, 0, 2, 6, 0, 5, 5, 4, 0, 0, 2, 2, 5, 6, 6, 3, 3, 1, 2, 5, 0, 3, 0, 3, 1, 5, 1, 6, 3, 3]

lemma cert_projection :
    (polyR0.all (· == 0) && (padd polyR (pneg rCoeffs)).all (· == 0)) = true := rfl

lemma cert_checks : polyR0.all (· == 0) = true ∧ (padd polyR (pneg rCoeffs)).all (· == 0) = true := by
  simpa only [Bool.and_eq_true] using cert_projection

lemma cert_no_b (h : S) : pval h polyR0 = 0 :=
  pval_zero_of_all _ cert_checks.1 h

lemma cert_r (h : S) : pval h polyR = pval h rCoeffs := by
  have hg := pval_zero_of_all _ cert_checks.2 h
  rw [pval_add,pval_neg,← sub_eq_add_neg] at hg
  exact sub_eq_zero.mp hg

def hp : P := [1,0,2,0,2,0,1]
def bp : P := [0,1,0,6]
def cp : P := [3,6,5]

def step (j : ℕ) (p : P) : P :=
  padd (pmul (pmul hp bp) (pder p))
    (pmul (padd (pmul hp cp) (pscale ((j : K)+3) (pmul bp (pder hp)))) p)

def jets : ℕ → P
  | 0 => rCoeffs
  | j+1 => step j (jets j)

def jet1 : P := [2, 2, 5, 3, 3, 4, 6, 4, 6, 0, 3, 6, 4, 1, 5, 2, 5, 0, 5, 3, 2, 2, 1, 3, 0, 6, 6, 0, 5, 6, 4, 5, 6, 0, 6, 0, 6, 2, 3, 6, 4, 0, 2, 5, 5, 0, 5, 5, 2, 0, 4, 6, 3, 2, 6, 0, 6, 0, 6, 5, 4, 6, 5, 0, 6, 6, 0, 3, 1, 2, 2, 3, 5, 0, 5, 2, 5, 1, 4, 6, 3, 0, 6, 4, 6, 4, 3, 3, 5, 2, 2]
lemma jet1_check : step 0 rCoeffs = jet1 := by rfl

def jet2 : P := [6, 6, 0, 2, 6, 1, 2, 3, 2, 5, 5, 4, 4, 0, 5, 6, 4, 5, 3, 4, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 5, 3, 1, 6, 3, 6, 0, 6, 6, 6, 6, 5, 4, 0, 4, 0, 1, 4, 1, 2, 1, 4, 1, 0, 4, 0, 4, 5, 6, 6, 6, 6, 0, 6, 3, 6, 1, 3, 5, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 4, 3, 5, 4, 6, 5, 0, 4, 4, 5, 5, 2, 3, 2, 1, 6, 2, 0, 6, 6]
lemma jet2_check : step 1 jet1 = jet2 := by rfl

def jet3 : P := [4, 4, 5, 3, 6, 1, 5, 4, 0, 1, 5, 0, 3, 6, 1, 3, 3, 0, 3, 4, 3, 6, 0, 1, 0, 1, 4, 3, 2, 2, 6, 1, 0, 5, 0, 6, 4, 1, 3, 4, 3, 1, 1, 5, 3, 3, 3, 2, 4, 1, 6, 0, 5, 1, 5, 0, 6, 1, 4, 2, 3, 3, 3, 5, 1, 1, 3, 4, 3, 1, 4, 6, 0, 5, 0, 1, 6, 2, 2, 3, 4, 1, 0, 1, 0, 6, 3, 4, 3, 0, 3, 3, 1, 6, 3, 0, 5, 1, 0, 4, 5, 1, 6, 3, 5, 4, 4]
lemma jet3_check : step 2 jet2 = jet3 := by rfl

def jet4 : P := [5, 5, 0, 2, 5, 6, 6, 1, 6, 3, 5, 0, 3, 2, 0, 4, 4, 5, 0, 3, 1, 3, 3, 5, 5, 0, 5, 3, 0, 2, 4, 4, 1, 4, 0, 0, 5, 3, 3, 2, 2, 0, 2, 3, 6, 4, 4, 3, 0, 2, 6, 3, 2, 0, 4, 0, 1, 2, 1, 0, 4, 0, 2, 3, 6, 2, 0, 3, 4, 4, 6, 3, 2, 0, 2, 2, 3, 3, 5, 0, 0, 4, 1, 4, 4, 2, 0, 3, 5, 0, 5, 5, 3, 3, 1, 3, 0, 5, 4, 4, 0, 2, 3, 0, 5, 3, 6, 1, 6, 6, 5, 2, 0, 5, 5]
lemma jet4_check : step 3 jet3 = jet4 := by rfl

def jet5 : P := [1, 1, 1, 6, 5, 1, 6, 2, 6, 1, 0, 3, 6, 6, 3, 3, 5, 6, 6, 0, 1, 6, 1, 2, 2, 1, 6, 5, 4, 1, 2, 1, 4, 1, 4, 6, 6, 4, 0, 2, 1, 4, 3, 4, 5, 0, 1, 3, 4, 6, 5, 5, 2, 1, 0, 5, 2, 4, 0, 6, 5, 6, 5, 6, 0, 4, 2, 5, 0, 1, 2, 5, 5, 6, 4, 3, 1, 0, 5, 4, 3, 4, 1, 2, 0, 4, 6, 6, 4, 1, 4, 1, 2, 1, 4, 5, 6, 1, 2, 2, 1, 6, 1, 0, 6, 6, 5, 3, 3, 6, 6, 3, 0, 1, 6, 2, 6, 1, 5, 6, 1, 1, 1]
lemma jet5_check : step 4 jet4 = jet5 := by rfl

def jet6 : P := [3, 3, 5, 0, 1, 1, 4, 4, 3, 2, 4, 3, 2, 4, 5, 2, 2, 3, 0, 1, 0, 2, 5, 3, 6, 6, 6, 3, 4, 1, 0, 1, 2, 2, 3, 6, 2, 0, 4, 5, 0, 1, 4, 5, 2, 0, 0, 5, 6, 1, 3, 0, 1, 6, 6, 5, 3, 1, 1, 4, 0, 2, 5, 1, 1, 5, 1, 1, 5, 2, 0, 4, 1, 1, 3, 5, 6, 6, 1, 0, 3, 1, 6, 5, 0, 0, 2, 5, 4, 1, 0, 5, 4, 0, 2, 6, 3, 2, 2, 1, 0, 1, 4, 3, 6, 6, 6, 3, 5, 2, 0, 1, 0, 3, 2, 2, 5, 4, 2, 3, 4, 2, 3, 4, 4, 1, 1, 0, 5, 3, 3]
lemma jet6_check : step 5 jet5 = jet6 := by rfl

lemma jets_three : jets 3 = jet3 := by
  change step 2 (step 1 (step 0 rCoeffs)) = _
  rw [jet1_check,jet2_check,jet3_check]

lemma jets_six : jets 6 = jet6 := by
  change step 5 (step 4 (step 3 (jets 3))) = _
  rw [jets_three,jet4_check,jet5_check,jet6_check]

lemma cert_jet :
    (padd (jets 6) (pmul (base.pow hp 4) (jets 3))).all (· == 0) = true := by
  rw [jets_six,jets_three]
  rfl

lemma pval_hp (h : S) : pval h hp = 1+2*h^2+2*h^4+h^6 := by
  simp only [hp,pval,map_ofNat,map_one,map_zero,mul_zero,add_zero,zero_add,mul_one]
  ring

lemma pval_bp (h : S) : pval h bp = h*(1-h^2) := by
  simp only [bp,pval,map_ofNat,map_one,map_zero,mul_zero,add_zero,zero_add,mul_one]
  linear_combination h^3*c7

lemma pval_cp (h : S) : pval h cp = 3*(1-h^2)+6*h*(1-h) := by
  simp only [cp,pval,map_ofNat,map_one,map_zero,mul_zero,add_zero,zero_add,mul_one]
  linear_combination 2*h^2*c7

lemma pval_step (h : S) (j : ℕ) (p : P) :
    pval h (step j p) = pval h hp*pval h bp*pval h (pder p) +
      (pval h hp*pval h cp + ((j : S)+3)*pval h bp*pval h (pder hp))*pval h p := by
  simp [step,map_ofNat, mul_assoc]

lemma jet_zero (h : S) :
    pval h (jets 6) + pval h hp ^ 4 * pval h (jets 3) = 0 := by
  simpa only [pval_add,pval_mul,(base_good h).pow] using
    pval_zero_of_all _ cert_jet h

end Cert

open Cert

abbrev H : S := pval h hp
abbrev Hb : S := pval h bp
abbrev H' : S := pval h (pder hp)
abbrev C0 : S := pval h cp
abbrev X4 : S := x^4

lemma Hb_eq : Hb = h*(1-h^2) := pval_bp h
lemma H_eq : H = 1+2*h^2+2*h^4+h^6 := pval_hp h
lemma C0_eq : C0 = 3*(1-h^2)+6*h*(1-h) := pval_cp h

lemma h_der : D h = X4*Hb := by
  rw [Hb_eq]
  let lu := V 8 (logD A)
  let lz := V 8 (logD B)
  let lx := logD x
  have hux : D u = u*lu := by
    rw [u,dvl 8 (by decide) A cA]
    simpa [c8,lu]
  have hzx : D z = z*lz := by
    rw [z,dvl 8 (by decide) B cB]
    simpa [c8,lz]
  have hxx : D x = x*lx := D_log x x_c
  have hu := congrArg D u_coord
  have hz := congrArg D z_coord
  have hu₂ : D (u^2) = u^2*(2*lu) := by
    simpa only [one_mul, Nat.cast_ofNat] using D_pow_scaled u 1 lu (by simpa only [one_mul] using hux) 2
  have hz₂ : D (z^2) = z^2*(2*lz) := by
    simpa only [one_mul, Nat.cast_ofNat] using D_pow_scaled z 1 lz (by simpa only [one_mul] using hzx) 2
  have hx₂ : D (x^2) = x^2*(2*lx) := by
    simpa only [one_mul, Nat.cast_ofNat] using D_pow_scaled x 1 lx (by simpa only [one_mul] using hxx) 2
  rw [hu₂,dm,hx₂,map_add,D.map_one_eq_zero,zero_add,u_coord] at hu
  rw [hz₂,dm,hx₂,map_sub,D.map_one_eq_zero,zero_sub,z_coord] at hz
  have hu' : 2*(1+h)*(lu-lx) = D h := by
    apply mul_left_cancel₀ (pow_ne_zero 2 x_ne)
    linear_combination hu
  have hz' : 2*(1-h)*(lz-lx) = -D h := by
    apply mul_left_cancel₀ (pow_ne_zero 2 x_ne)
    linear_combination hz
  have hL := congrArg (expand (R := K) 8 (by decide)) theta_log
  change V 8 (4*(logD B-logD A)) = V 8 (-(A^4-B^4)) at hL
  simp only [vpr,vs,vn,vpw,show V 8 (4:S) = 4 from V_nat 8 (by decide) 4] at hL
  change 4*(lz-lu) = -(u^4-z^4) at hL
  have hdiff : u^4-z^4 = 4*x^4*h := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul u,pow_mul z,u_coord,z_coord]
    ring
  have hl : lz-lu = -(x^4*h) := by
    apply two_cancel
    apply two_cancel
    linear_combination hL - hdiff
  apply two_cancel
  linear_combination (1+h)*hz' - (1-h)*hu' - 2*(1-h^2)*hl

lemma coord_hasse : x^12*H = 1 := by
  have he := congrArg (expand (R := K) 8 (by decide)) hasse_one
  change V 8 (hasse A B) = V 8 1 at he
  simp only [hasse,va2,vpr,vpw,vn,vo] at he
  change hasse u z = 1 at he
  have hu : u^4 = (x^2*(1+h))^2 := by rw [←u_coord,← pow_mul]
  have hz : z^4 = (x^2*(1-h))^2 := by rw [←z_coord,← pow_mul]
  unfold hasse at he
  rw [mul_pow,hu,hz] at he
  rw [H_eq]
  linear_combination he + (x^12*(h^6+4*h^4+4*h^2+1))*c7

lemma e_hasse : X4^3*H = 1 := by simpa only [← pow_mul] using coord_hasse
lemma H_ne : H ≠ 0 := by
  intro hh
  have he := e_hasse
  rw [hh,mul_zero] at he
  exact zero_ne_one he

lemma D_H : D H = X4*Hb*H' := by rw [D_pval,h_der]

lemma D_x_scaled : H*D x = x*(4*X4*Hb*H') := by
  have hh := congrArg D coord_hasse
  rw [dm,dp,D_H,D.map_one_eq_zero] at hh
  norm_num at hh
  have ht : 12*H*D x + x^5*Hb*H' = 0 := by
    apply (mul_left_cancel₀ (pow_ne_zero 11 x_ne))
    linear_combination hh
  linear_combination 3*ht - (5*H*D x + x^5*Hb*H')*c7

lemma D_e_scaled : H*D X4 = X4*(2*X4*Hb*H') := by
  have hh := D_pow_scaled x H (4*X4*Hb*H') D_x_scaled 4
  simp only [Nat.cast_ofNat] at hh
  linear_combination hh + (2*X4^2*Hb*H')*c7

def amplitude : S := x^167*bb*cc*dd

lemma amp_eighth : amplitude^8 = 2*x^1336*(h^3*(1+h)^6) := by
  have hb : bb^8 = (1+h)^4 := by rw [show (8 : ℕ) = 2*4 by decide,pow_mul,bb_quad]
  have hc : cc^4 = 4*h := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,cc_quad,h]
    ring
  have hc8 : cc^8 = 16*h^2 := by
    rw [show (8 : ℕ) = 4*2 by decide,pow_mul,hc]
    ring
  have hd : dd^8 = 64*(1+h)^2*h := by
    rw [show (8 : ℕ) = 2*4 by decide,pow_mul,dd_quad,mul_pow,mul_pow,hc]
    rw [show bb^4 = (1+h)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,bb_quad]]
    ring
  unfold amplitude
  rw [mul_pow,mul_pow,mul_pow, ←pow_mul,hb,hc8,hd]
  linear_combination (146*x^1336*h^3*(1+h)^6)*c7

lemma D_amp_factor :
    D (h^3*(1+h)^6) = (h^3*(1+h)^6)*(X4*C0) := by
  have h₂ : 1*D h = h*(X4*(1-h^2)) := by rw [h_der,Hb_eq]; ring
  have h₃ : 1*D (1+h) = (1+h)*(X4*h*(1-h)) := by
    rw [map_add,D.map_one_eq_zero,zero_add,h_der,Hb_eq]
    ring
  have hh := D_pow_scaled h 1 _ h₂ 3
  have hh' := D_pow_scaled (1+h) 1 _ h₃ 6
  simp only [one_mul,Nat.cast_ofNat] at hh hh'
  rw [dm,hh,hh',C0_eq]
  ring

lemma amp_scaled : H*D amplitude = amplitude*(X4*(H*C0+3*Hb*H')) := by
  have ht := D_pow_scaled x H (4*X4*Hb*H') D_x_scaled 1336
  simp only [Nat.cast_ofNat] at ht
  have hd : H*D (amplitude^8) = amplitude^8*(X4*(H*C0+3*Hb*H')) := by
    rw [amp_eighth]
    rw [dm,dm,show D (2:S) = 0 from D_nat 2,zero_mul,zero_add,D_amp_factor]
    linear_combination (2*(h^3*(1+h)^6))*ht +
      (1526*x^1336*(h^3*(1+h)^6)*X4*Hb*H')*c7
  rw [dp] at hd
  norm_num at hd
  rw [c8,one_mul] at hd
  by_cases ha : amplitude = 0
  · simp [ha]
  · apply mul_left_cancel₀ (pow_ne_zero 7 ha)
    linear_combination hd

def derivatives (j : ℕ) : S := (D : S → S)^[j] (amplitude*pval h rCoeffs)

lemma jet_correct (j : ℕ) : H^j * derivatives j = amplitude*X4^j*pval h (jets j) := by
  induction j with
  | zero => simp [derivatives,jets]
  | succ j ih =>
    have hh := D_pow_scaled H H (X4*Hb*H') (by rw [D_H]) j
    have he := D_pow_scaled X4 H (2*X4*Hb*H') D_e_scaled j
    have hd := congrArg D ih
    rw [dm,dm,dm,D_pval,h_der] at hd
    rw [show derivatives (j+1) = D (derivatives j) by
      unfold derivatives
      rw [Function.iterate_succ_apply'], pow_succ, jets, pval_step]
    linear_combination H*hd - derivatives j*hh + (X4^j*pval h (jets j))*amp_scaled +
      (amplitude*pval h (jets j))*he - ((j:S)*X4*Hb*H')*ih

lemma projected_D : derivatives 6 + derivatives 3 = 0 := by
  have h₆ := jet_correct 6
  have h₃ := jet_correct 3
  have hh : H^3*X4^3 = H^4*X4^6 := by
    linear_combination -(H^3*X4^3)*e_hasse
  have h₃' : H^6*derivatives 3 = amplitude*(H^3*X4^3)*pval h (jets 3) := by
    linear_combination H^3*h₃
  rw [hh] at h₃'
  apply mul_left_cancel₀ (pow_ne_zero 6 H_ne)
  linear_combination h₆ + h₃' + (amplitude*X4^6)*jet_zero h

def evalA : Q1 → S := qval (pval h) aa
def evalB : Q2 → S := qval evalA bb
def evalC : Q3 → S := qval evalB cc
def evalD : Q4 → S := qval evalC dd

lemma ua_value : pval h ua = h := by simp [ua,pval]
lemma ea_good : Good oa evalA := quad_good (base_good h) ua aa (by rw [ua_value,h])

lemma ea_lift (p : P) : evalA (liftQ base p) = pval h p :=
  qval_lift base (base_good h) aa p
lemma ea_root : evalA (rootQ base) = aa := qval_root base (base_good h) aa

lemma ub_value : evalA ub = 1+h := by
  rw [ub,ea_lift]
  simp [pval]

lemma eb_good : Good ob evalB := quad_good ea_good ub bb (by rw [ub_value,bb_quad])

lemma eb_lift (p : Q1) : evalB (liftQ oa p) = evalA p := qval_lift oa ea_good bb p
lemma eb_root : evalB (rootQ oa) = bb := qval_root oa ea_good bb

lemma uc_value : evalB uc = 2*aa := by
  rw [uc,eb_good.add,eb_lift,ea_root]
  ring

lemma ec_good : Good oc evalC := quad_good eb_good uc cc (by rw [uc_value,cc_quad])

lemma ec_lift (p : Q2) : evalC (liftQ ob p) = evalB p := qval_lift ob eb_good cc p
lemma ec_root : evalC (rootQ ob) = cc := qval_root ob eb_good cc

lemma ud_value : evalC ud = 2*bb*cc := by
  rw [ud,ec_good.mul,ec_good.add,ec_lift,eb_root,ec_root]
  ring

lemma ed_good : Good od evalD := quad_good ec_good ud dd (by rw [ud_value,dd_quad])

lemma ed_lift (p : Q3) : evalD (liftQ oc p) = evalC p := qval_lift oc ec_good dd p
lemma ed_root : evalD (rootQ oc) = dd := qval_root oc ec_good dd
lemma ed_a : evalD va = aa := by rw [va,ed_lift,ec_lift,eb_lift,ea_root]
lemma ed_b : evalD vb = bb := by rw [vb,ed_lift,ec_lift,eb_root]
lemma ed_c : evalD vc = cc := by rw [vc,ed_lift,ec_root]
lemma ed_d : evalD vd = dd := ed_root

lemma eva_frob (p : Q1) : evalA (fa p) = (evalA p)^7 :=
  qval_frob (base_good h) ua aa (by rw [ua_value,h]) pFrob (pval_frob h) p
lemma evb_frob (p : Q2) : evalB (fb p) = (evalB p)^7 :=
  qval_frob ea_good ub bb (by rw [ub_value,bb_quad]) fa eva_frob p
lemma evc_frob (p : Q3) : evalC (fc p) = (evalC p)^7 :=
  qval_frob eb_good uc cc (by rw [uc_value,cc_quad]) fb evb_frob p
lemma evd_frob (p : Q4) : evalD (fd p) = (evalD p)^7 :=
  qval_frob ec_good ud dd (by rw [ud_value,dd_quad]) fc evc_frob p

lemma eval_normal :
    evalD normalForm =
      ((1+aa+dd)^8-(1+aa+dd)^4*(1+aa-dd)^4+(1+aa-dd)^8) *
        (1+aa-dd)^5 * ((1+aa+dd)^4*(bb+cc)^6*(1+aa)^12)^7 := by
  rw [← normalForm_eq]
  have hp8 (f : S) : f^7*f = f^8 := (pow_succ f 7).symm
  have hp12 (f : S) : f^7*f^5 = f^12 := (pow_add f 7 5).symm
  simp only [numForm,ed_good.add,ed_good.sub,ed_good.mul,ed_good.pow,ed_good.one,
    evd_frob,ed_a,ed_b,ed_c,ed_d,hp8,hp12]

lemma normalize_numerator : numerator = x^167*evalD normalForm := by
  have hw : w = A - V 4 A := rfl
  have ha : A = x*(1+aa+dd) := by
    linear_combination -aa_x - dd_x - y_eq - hw
  have hb : B = x*(1+aa-dd) := by
    linear_combination theta_add - aa_x + dd_x - y_eq + hw
  have hc : V 2 A = x*(bb+cc) := by linear_combination -bb_x-cc_x-v_eq
  have hd : V 4 A = x*(1+aa) := by linear_combination -aa_x-y_eq
  unfold numerator theta8
  rw [hc,hd,ha,hb,eval_normal]
  generalize (1+aa+dd) = a
  generalize (1+aa-dd) = b
  generalize (bb+cc) = c
  generalize (1+aa) = d
  simp only [mul_pow]
  ring

lemma grade_pval (p : P) : Grade 0 (pval h p) := by
  induction p with
  | nil => simp only [pval]; exact fun n _ => map_zero _
  | cons c p ih =>
    exact grade_add (grade_C c) (grade_mul0 grd_h ih)

lemma proj_ea (r : ℕ) (p : Q1) : proj r (evalA p) =
    (if r=0 then pval h p.1 else 0) + (if r=4 then aa*pval h p.2 else 0) := by
  unfold evalA qval
  rw [proj_add,proj_grade _ _ _ (grade_pval p.1)]
  rw [proj_grade r 4 _ (grade_mul (r:=4) (s:=0) (by decide) (by decide) grd_aa (grade_pval p.2))]

lemma proj_eb (r : ℕ) (hr : r<8) (p : Q2) :
    proj r (evalB p) = proj r (evalA p.1) + bb*proj r (evalA p.2) := by
  unfold evalB qval
  rw [proj_add]
  simpa only [zero_add,Nat.mod_eq_of_lt hr] using
    congrArg (proj r (evalA p.1) + ·) (proj_mul 0 r (by decide) hr (g := evalA p.2) grd_bb)

lemma proj_ec3 (p : Q3) : proj 3 (evalC p) = 0 := by
  unfold evalC qval
  rw [proj_add,show proj 3 (cc*evalB p.2) = cc*proj 1 (evalB p.2) from
    proj_mul 2 1 (by decide) (by decide) grd_cc]
  simp [proj_eb 3 (by decide),proj_eb 1 (by decide),proj_ea]

lemma proj_ec2 (p : Q3) :
    proj 2 (evalC p) = cc*(pval h p.2.1.1+bb*pval h p.2.2.1) := by
  unfold evalC qval
  rw [proj_add,show proj 2 (cc*evalB p.2) = cc*proj 0 (evalB p.2) from
    proj_mul 2 0 (by decide) (by decide) grd_cc]
  simp [proj_eb 2 (by decide),proj_eb 0 (by decide),proj_ea]

lemma proj_ed3 (p : Q4) :
    proj 3 (evalD p) = dd*(cc*(pval h p.2.2.1.1+bb*pval h p.2.2.2.1)) := by
  unfold evalD qval
  rw [proj_add,proj_ec3,zero_add,show proj 3 (dd*evalC p.2) = dd*proj 2 (evalC p.2) from
    proj_mul 1 2 (by decide) (by decide) grd_dd,proj_ec2]

lemma projected_numerator : proj 3 numerator = amplitude*pval h rCoeffs := by
  rw [normalize_numerator,
    show proj 3 (x^167*evalD normalForm) = x^167*proj 3 (evalD normalForm) from
      proj_mul 0 3 (by decide) (by decide) (grade_pow0 grd_x 167),
    proj_ed3]
  change x^167*(dd*(cc*(pval h polyR0+bb*pval h polyR))) = _
  rw [cert_no_b,cert_r,zero_add]
  unfold amplitude
  ring

lemma coeff_iterates (j n : ℕ) (f : S) :
    coeff n ((D : S → S)^[j] f) = (n : K)^j * coeff n f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',cd,ih,pow_succ]; ring

lemma numerator_zero (n : ℕ) (h8 : n%8=3) (h7 : n%7=1 ∨ n%7=2 ∨ n%7=4) :
    coeff n numerator = 0 := by
  have hh := congrArg (coeff n) projected_D
  unfold derivatives at hh
  simp only [map_add,map_zero,coeff_iterates,← projected_numerator,coeff_proj,if_pos h8] at hh
  have hcast : (n : K) = (n%7 : ℕ) := (ZMod.natCast_mod n 7).symm
  rw [hcast] at hh
  have hc (a : K) (h3 : a^3=1) : a^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,h3,one_pow]
  have h3 : (((n%7 : ℕ) : K)^3) = 1 := by
    rcases h7 with h7 | h7 | h7 <;> rw [h7] <;> decide
  simp only [hc _ h3,h3,one_mul,← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by decide)

lemma target_count (n : ℕ) (hn : n%56∈({11,43,51} : Finset ℕ)) :
    7 ∣ OMA.S_arxiv_2603_08510.overpartitionCount (2^4*n) := by
  have hr : n%56=11 ∨ n%56=43 ∨ n%56=51 := by simpa using hn
  have hcoeff : coeff n (U 16 overG) = 0 := by
    rw [over_numer_exp,coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hh : 56 ∣ p.2
    · have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      have hh' := Nat.dvd_iff_mod_eq_zero.mp hh
      have hmod : p.1%56 = n%56 := by omega
      have h8 : p.1%8=3 := by omega
      have h7 : p.1%7=1 ∨ p.1%7=2 ∨ p.1%7=4 := by omega
      rw [numerator_zero _ h8 h7,zero_mul]
    · rw [cv 56 (by decide) (overG^24) p.2,if_neg hh,mul_zero]
  have hc : (OMA.S_arxiv_2603_08510.overpartitionCount (16*n) : K) = 0 := by
    simpa only [cu,coeff_overG] using hcoeff
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

end
end WeiModSeven

theorem OMA.solution : OMA.R_arxiv_2603_08510_R1.H1 := by
  exact WeiModSeven.target_count
