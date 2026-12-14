import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R1
import Mathlib

/-!
# A spectral criterion for inverse growth

Dubuc (1998) established the circular case. The proof here allows a matrix
of averaged letters in place of the cycle. Perturb the matrix by a small
positive multiple of the sum of all letters. If a set fails to grow under
short words, the successive increments in its expected deficit are nonnegative.
Cayley–Hamilton gives a strictly positive linear relation among them.
-/
noncomputable section
namespace CernySpectrum
open Finset Matrix
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def tailCoeff (B : Mat n) (i : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), if i < j then B.charpoly.coeff j else 0

/-- For a stochastic matrix these are the coefficients of χ(X)/(X−1). -/
def PositiveTails (B : Mat n) : Prop := ∀ i < n, 0 < tailCoeff B i

lemma stable {B : Mat n} (hb : PositiveTails B) (A : Mat n) :
    ∃ t : ℝ, 0 < t ∧ PositiveTails (B + t • A) := by
  let P : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.of fun i j => Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)
  have hcoeff (i : ℕ) :
      Continuous (fun t : ℝ => (B + t • A).charpoly.coeff i) := by
    convert (P.charpoly.coeff i).continuous using 1
    funext t
    have hp : B + t • A = P.map (Polynomial.evalRingHom t) := by
      ext j k
      simp [P]
      exact mul_comm _ _
    rw [hp, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hcont (i : ℕ) : Continuous (fun t : ℝ => tailCoeff (B + t • A) i) := by
    apply continuous_finsetSum
    intro j _
    by_cases hij : i < j
    · simpa [hij] using hcoeff j
    · simp [hij, continuous_const]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), PositiveTails (B + t • A) := by
    simp only [PositiveTails, ← Finset.mem_range]
    rw [Filter.eventually_all_finset]
    intro i hi
    apply (hcont i).continuousAt.continuousWithinAt.eventually
    exact lt_mem_nhds (by simpa using hb i (mem_range.mp hi))
  exact ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).and hev).exists

lemma char_sum (B : Mat n) :
    ∑ j ∈ range (n+1), B.charpoly.coeff j • B^j = 0 := by
  have h := B.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  exact h

lemma char_at (B : Mat n) (x : Fin n → ℝ) (q : Fin n) :
    ∑ j ∈ range (n+1), B.charpoly.coeff j * ((B^j) *ᵥ x) q = 0 := by
  have h := congrArg (fun A : Mat n => (A *ᵥ x) q) (char_sum B)
  simpa only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.zero_mulVec, Pi.zero_apply] using h

def mass (x : Fin n → ℝ) := ∑ q, x q

lemma tail_identity (B : Mat n) (x : Fin n → ℝ) (hx : mass x = 0) (d : ℕ → ℝ)
    (hd : ∀ i, mass ((B^(i+1)) *ᵥ x) = mass ((B^i) *ᵥ x) + d i) :
    ∑ i ∈ range n, tailCoeff B i * d i = 0 := by
  have step (j : ℕ) : mass ((B^j) *ᵥ x) = ∑ i ∈ range j, d i := by
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [hd, ih, sum_range_succ]
  have ch : ∑ j ∈ range (n+1), B.charpoly.coeff j * mass ((B^j) *ᵥ x) = 0 := by
    simp only [mass, Finset.mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun q _ => char_at B x q
  rw [← ch]
  simp only [tailCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_filter, step, Finset.mul_sum]
  have h : (range n).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    have := mem_range.mp hj
    omega
  rw [h]

end CernySpectrum
end

noncomputable section
namespace CernySpectrum
open Finset Matrix
variable {n : ℕ}

abbrev Arrow (n : ℕ) := Fin n → Fin n

def track : List (Arrow n) → Arrow n
  | [] => id
  | f :: w => track w ∘ f

def letter (f : Arrow n) : Mat n :=
  Matrix.of fun i j => if f i = j then 1 else 0

lemma letter_act (f : Arrow n) (x : Fin n → ℝ) : letter f *ᵥ x = x ∘ f := by
  ext i
  simp [Matrix.mulVec, dotProduct, letter]

def valid (L : Finset (Arrow n)) (w : List (Arrow n)) : Prop :=
  ∀ f ∈ w, f ∈ L

lemma valid_cons {L : Finset (Arrow n)} {w : List (Arrow n)} {f : Arrow n} :
    valid L (f :: w) ↔ f ∈ L ∧ valid L w := by simp [valid]

/-- Compatibility holds for any nonnegative weighted sum of letters. -/
def Compatible (L : Finset (Arrow n)) (B : Mat n) : Prop :=
  ∀ (x : Fin n → ℝ) (f : Arrow n),
    (∀ g ∈ L, 0 ≤ mass (x ∘ g ∘ f)) → 0 ≤ mass ((B *ᵥ x) ∘ f)

def allLetters (L : Finset (Arrow n)) : Mat n := ∑ g ∈ L, letter g

lemma mass_perturb (L : Finset (Arrow n)) (B : Mat n) (t : ℝ)
    (f : Arrow n) (x : Fin n → ℝ) :
    mass (((B + t • allLetters L) *ᵥ x) ∘ f) =
      mass ((B *ᵥ x) ∘ f) + t * ∑ g ∈ L, mass (x ∘ g ∘ f) := by
  simp only [mass, allLetters, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    letter_act, sum_add_distrib, ← mul_sum]
  congr 2
  exact sum_comm

lemma reflect_empty {L : Finset (Arrow n)} {B : Mat n} (hb : Compatible L B)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (i : ℕ) (f : Arrow n)
    (h : ∀ w, valid L w → w.length = i → 0 ≤ mass (x ∘ track w ∘ f)) :
    0 ≤ mass ((((B + t • allLetters L)^i) *ᵥ x) ∘ f) ∧
      (mass ((((B + t • allLetters L)^i) *ᵥ x) ∘ f) = 0 →
        ∀ w, valid L w → w.length = i → mass (x ∘ track w ∘ f) = 0) := by
  induction i generalizing f with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    refine ⟨h [] (by simp [valid]) rfl, ?_⟩
    intro hx w _ hw
    rw [List.length_eq_zero_iff.mp hw]
    exact hx
  | succ i ih =>
    let y := ((B + t • allLetters L)^i) *ᵥ x
    have hr (g) (hg : g ∈ L) := ih (g ∘ f) fun w hw hlen =>
      h (g :: w) (valid_cons.mpr ⟨hg,hw⟩) (by simp [hlen])
    have hn : ∀ g ∈ L, 0 ≤ mass (y ∘ g ∘ f) := fun g hg => (hr g hg).1
    have hu := hb y f hn
    rw [pow_succ', ← Matrix.mulVec_mulVec, mass_perturb]
    refine ⟨add_nonneg hu (mul_nonneg ht.le (sum_nonneg hn)), ?_⟩
    intro he w hw hlen
    have hz : ∑ g ∈ L, mass (y ∘ g ∘ f) = 0 := by
      by_contra hne
      have hp := mul_pos ht (lt_of_le_of_ne (sum_nonneg hn) (Ne.symm hne))
      exact (ne_of_gt (add_pos_of_nonneg_of_pos hu hp)) he
    cases w with
    | nil => simp at hlen
    | cons g w =>
      obtain ⟨hg,hw⟩ := valid_cons.mp hw
      exact (hr g hg).2 ((sum_eq_zero_iff_of_nonneg hn).mp hz g hg) w hw
        (Nat.succ.inj hlen)

lemma equal_short {L : Finset (Arrow n)} {B : Mat n} (hb : Compatible L B)
    (htail : PositiveTails B) (hstat : ∀ y, mass (B *ᵥ y) = mass y)
    (x : Fin n → ℝ) (hx : mass x = 0)
    (h : ∀ w, valid L w → w.length ≤ n → 0 ≤ mass (x ∘ track w)) :
    ∀ w, valid L w → w.length ≤ n → mass (x ∘ track w) = 0 := by
  obtain ⟨t,ht,hp⟩ := stable htail (allLetters L)
  let P := B + t • allLetters L
  let d (i : ℕ) := mass ((P^(i+1)) *ᵥ x) - mass ((P^i) *ᵥ x)
  have hd (i : ℕ) : mass ((P^(i+1)) *ᵥ x) = mass ((P^i) *ᵥ x) + d i := by
    simp [d]
  have hn (i : ℕ) (hi : i ∈ range n) : 0 ≤ d i := by
    have hr := mem_range.mp hi
    have hstep (g : Arrow n) (hg : g ∈ L) : 0 ≤ mass (((P^i) *ᵥ x) ∘ g) :=
      (reflect_empty hb ht x i g fun w hw hlen =>
        h (g :: w) (valid_cons.mpr ⟨hg, hw⟩) (by simp [hlen, hr])).1
    have hu := mass_perturb L B t id ((P^i) *ᵥ x)
    simp only [Function.comp_id, hstat] at hu
    unfold d
    rw [pow_succ', ← Matrix.mulVec_mulVec, show mass (P *ᵥ ((P^i) *ᵥ x)) = _ from hu,
      add_sub_cancel_left]
    exact mul_nonneg ht.le (sum_nonneg hstep)
  have hz (i : ℕ) (hi : i < n) : d i = 0 := by
    have he := tail_identity P x hx d hd
    have hm : ∀ j ∈ range n, 0 ≤ tailCoeff P j * d j :=
      fun j hj => mul_nonneg (hp j (mem_range.mp hj)).le (hn j hj)
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hm).mp he i
      (mem_range.mpr hi))).resolve_left (hp i hi).ne'
  have hy (i : ℕ) (hi : i ≤ n) : mass ((P^i) *ᵥ x) = 0 := by
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [hd, hz _ hi, ih (by omega), add_zero]
  intro w hw hl
  exact (reflect_empty hb ht x w.length id fun v hv hvlen => h v hv (hvlen ▸ hl)).2
    (hy w.length hl) w hw rfl

end CernySpectrum
end

noncomputable section
namespace CernySpectrum
open Finset Matrix
variable {n : ℕ}

lemma all_equal {L : Finset (Arrow n)} (x : Fin n → ℝ)
    (h : ∀ w, valid L w → w.length ≤ n → mass (x ∘ track w) = 0) :
    ∀ w, valid L w → mass (x ∘ track w) = 0 := by
  let Z : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
  have mem (y : Fin n → ℝ) : y ∈ Z.ker ↔ mass y = 0 := by
    simp [LinearMap.mem_ker, Z, mass]
  let V (k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ {y | ∃ w, valid L w ∧ w.length ≤ k ∧ y = x ∘ track w}
  have gen (w) (hw : valid L w) {k} (hk : w.length ≤ k) : x ∘ track w ∈ V k :=
    Submodule.subset_span ⟨w, hw, hk, rfl⟩
  have mono {j k} (hjk : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, hw, hl, rfl⟩
    exact ⟨w, hw, hl.trans hjk, rfl⟩
  have eq : ∃ i ≤ n, V (i+1) ≤ V i := by
    by_contra! bad
    have hd (i) (hi : i ≤ n+1) : i ≤ Module.finrank ℝ (V i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hs : V i < V (i+1) := lt_of_le_not_ge (mono (by omega)) (bad i (by omega))
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hs)
    have hl := Submodule.finrank_le (V (n+1))
    rw [Module.finrank_pi, Fintype.card_fin] at hl
    exact (Nat.not_succ_le_self n) ((hd _ le_rfl).trans hl)
  obtain ⟨i, hi, he⟩ := eq
  have closed {f} (hf : f ∈ L) : V i ≤ (V i).comap (LinearMap.funLeft ℝ ℝ f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hl, rfl⟩
    exact he (gen (f :: w) (valid_cons.mpr ⟨hf, hw⟩) (by simp [hl]))
  have all (w) (hw : valid L w) : x ∘ track w ∈ V i := by
    induction w with
    | nil => exact gen [] hw (Nat.zero_le _)
    | cons f w ih =>
      obtain ⟨hf,hw⟩ := valid_cons.mp hw
      exact closed hf (ih hw)
  have sub : V i ≤ Z.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,hl,rfl⟩
    exact (mem _).mpr (h w hw (hl.trans hi))
  exact fun w hw => (mem _).mp (sub (all w hw))

def Sync (L : Finset (Arrow n)) : Prop :=
  ∃ w, valid L w ∧ ∃ q, ∀ i, track w i = q

def back (f : Arrow n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => f i ∈ S

def deficit (S : Finset (Fin n)) (q : Fin n) : ℝ :=
  S.card - (if q ∈ S then (n : ℝ) else 0)

lemma mass_back (f : Arrow n) (S : Finset (Fin n)) :
    mass (deficit S ∘ f) = n * ((S.card : ℝ) - (back f S).card) := by
  simp only [mass, deficit, Function.comp_apply, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_filter, back]
  ring

/-- The inverse expansion statement does not require a cyclic permutation letter. -/
theorem spectral_expansion {L : Finset (Arrow n)} {B : Mat n}
    (hb : Compatible L B) (htail : PositiveTails B)
    (hstat : ∀ y, mass (B *ᵥ y) = mass y)
    (hr : Sync L) {S : Finset (Fin n)} (hS : 0 < S.card) (hSn : S.card < n) :
    ∃ w, valid L w ∧ w.length ≤ n ∧ S.card < (back (track w) S).card := by
  by_contra! hall
  have hn : (0 : ℝ) < n := by exact_mod_cast hS.trans hSn
  have hx : mass (deficit S) = 0 := by
    simpa [back] using mass_back (n := n) id S
  have h (w) (hw : valid L w) (hl : w.length ≤ n) : 0 ≤ mass (deficit S ∘ track w) := by
    rw [mass_back]
    exact mul_nonneg hn.le (sub_nonneg.mpr (by exact_mod_cast hall w hw hl))
  obtain ⟨w,hw,q,hq⟩ := hr
  have hz := all_equal (deficit S) (equal_short hb htail hstat _ hx h) w hw
  rw [mass_back] at hz
  have he : S.card = (back (track w) S).card := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn.ne')
  by_cases hm : q ∈ S
  · simp [back, hq, hm] at he
    omega
  · simp [back, hq, hm] at he
    simp [he] at hS

lemma track_append (u v : List (Arrow n)) : track (u ++ v) = track v ∘ track u := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [List.cons_append, track, ih, track]; rfl

/-- A synchronizing alphabet resets in quadratic time under the spectral test.
There is no rank restriction on its letters or connectedness assumption. -/
theorem spectral_bound {L : Finset (Arrow n)} {B : Mat n} (hn : 2 ≤ n)
    (hb : Compatible L B) (htail : PositiveTails B)
    (hstat : ∀ y, mass (B *ᵥ y) = mass y) (hr : Sync L) :
    ∃ w, valid L w ∧ w.length ≤ (n-1)^2 ∧ ∃ q, ∀ i, track w i = q := by
  have expand (k : ℕ) (S : Finset (Fin n)) (hs : 0 < S.card) (hc : n ≤ S.card + k) :
      ∃ u, valid L u ∧ u.length ≤ k*n ∧ ∀ i, track u i ∈ S := by
    induction k generalizing S with
    | zero =>
      have he : S = univ := eq_of_subset_of_card_le (subset_univ _)
        (by simpa using hc)
      exact ⟨[], by simp [valid], by simp, by simp [he]⟩
    | succ k ih =>
      by_cases hlt : S.card < n
      · obtain ⟨w,hw,hl,hg⟩ := spectral_expansion hb htail hstat hr hs hlt
        obtain ⟨u,hu,hk,hc'⟩ := ih _ (hs.trans hg) (by omega)
        refine ⟨u ++ w, ?_, ?_, ?_⟩
        · intro f hf
          exact (List.mem_append.mp hf).elim (hu f) (hw f)
        · rw [List.length_append, Nat.succ_mul]
          omega
        · intro i
          rw [track_append]
          exact (mem_filter.mp (hc' i)).2
      · have he : S = univ := eq_of_subset_of_card_le (subset_univ _)
          (by simpa using Nat.le_of_not_lt hlt)
        exact ⟨[], by simp [valid], by simp, by simp [he]⟩
  have pair : ∃ f ∈ L, ∃ q, 2 ≤ (back f {q}).card := by
    obtain ⟨w,hw,q,hq⟩ := hr
    have hi : ¬ ∀ f ∈ L, Function.Injective f := by
      intro hin
      have hinj : Function.Injective (track w) := by
        clear hq
        induction w with
        | nil => exact Function.injective_id
        | cons f w ih =>
          obtain ⟨hf,hw⟩ := valid_cons.mp hw
          exact (ih hw).comp (hin f hf)
      have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      obtain ⟨a,b,hne⟩ := exists_pair_ne (Fin n)
      exact hne (hinj ((hq a).trans (hq b).symm))
    push Not at hi
    obtain ⟨f,hf,hnot⟩ := hi
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨a,b,hab,hne⟩ := hnot
    refine ⟨f,hf,f a, ?_⟩
    have he : {a,b} ⊆ back f {f a} := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [back, hab]
    exact le_trans (by simp [hne]) (card_le_card he)
  obtain ⟨f,hf,q,hq⟩ := pair
  obtain ⟨w,hw,hl,hg⟩ := expand (n-2) _ (by omega : 0 < (back f {q}).card) (by omega)
  have he : (n-1)^2 = 1 + (n-2)*n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, show 2 + m - 1 = m + 1 by omega]
    ring
  refine ⟨w ++ [f], ?_, ?_, q, ?_⟩
  · intro g hg'
    rcases List.mem_append.mp hg' with h | h
    · exact hw g h
    · simpa [List.mem_singleton.mp h] using hf
  · rw [List.length_append, List.length_singleton]
    omega
  · intro i
    rw [track_append]
    exact mem_singleton.mp (mem_filter.mp (hg i)).2

end CernySpectrum
end

noncomputable section
namespace CernySpectrum
open Finset Matrix
variable {n : ℕ}

lemma power_act (g : Equiv.Perm (Fin n)) (i : ℕ) (x : Fin n → ℝ) (q : Fin n) :
    (((letter g)^i) *ᵥ x) q = x ((g^i) q) := by
  induction i generalizing q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, letter_act, Function.comp_apply, ih,
      pow_succ, Equiv.Perm.mul_apply]

lemma cycle_test (hn : 0 < n) (g : Equiv.Perm (Fin n)) (hc : g.IsCycle)
    (hs : g.support = univ) : PositiveTails (letter g) := by
  let B := letter g
  let q : Fin n := ⟨0,hn⟩
  have horder : orderOf g = n := by rw [hc.orderOf, hs, card_univ, Fintype.card_fin]
  have hfix (x : Fin n) : g x ≠ x := Equiv.Perm.mem_support.mp (by rw [hs]; exact mem_univ _)
  let p : Fin n → Fin n := fun i => (g^i.val) q
  have surj : Function.Surjective p := by
    intro x
    obtain ⟨j,hj⟩ := hc.exists_pow_eq (hfix q) (hfix x)
    have hl : j % orderOf g < n := by rw [horder]; exact Nat.mod_lt _ hn
    exact ⟨⟨j % orderOf g,hl⟩, (by simp [p, pow_mod_orderOf, hj])⟩
  have inj : Function.Injective p :=
    ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj,rfl⟩).1
  have zero (i : ℕ) (hi : 0 < i) (hi' : i < n) : B.charpoly.coeff i = 0 := by
    let x : Fin n → ℝ := fun r => if r = (g^i) q then 1 else 0
    have hh := char_at B x q
    rw [sum_range_succ, sum_eq_single_of_mem i (mem_range.mpr hi')] at hh
    · have hgi : q ≠ (g^i) q := by
        intro hgi
        have he : p ⟨0,hn⟩ = p ⟨i,hi'⟩ := by simpa [p] using hgi
        have h0 := congrArg Fin.val (inj he)
        exact hi.ne h0
      have hgn : g^n = 1 := by simpa [horder] using pow_orderOf_eq_one g
      simpa [B, power_act, hgn, x, hgi] using hh
    · intro j hj hne
      have hd : (g^j) q ≠ (g^i) q := fun hji =>
        hne (congrArg Fin.val (inj (show p ⟨j,mem_range.mp hj⟩ = p ⟨i,hi'⟩ from hji)))
      simp [B, power_act, x, hd]
  have top : B.charpoly.coeff n = 1 := by
    simpa using B.charpoly_monic.coeff_natDegree
  intro i hi
  change 0 < tailCoeff B i
  rw [tailCoeff, sum_range_succ, if_pos hi, top]
  have hu : ∑ j ∈ range n, (if i < j then B.charpoly.coeff j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    split
    · exact zero _ (by omega) (mem_range.mp hj)
    · rfl
  rw [hu]
  norm_num

lemma circular_bound (hn : 2 ≤ n) (g : Equiv.Perm (Fin n)) (hc : g.IsCycle)
    (hs : g.support = univ) {L : Finset (Arrow n)} (hg : (g : Arrow n) ∈ L)
    (hr : Sync L) : ∃ w, valid L w ∧ w.length ≤ (n-1)^2 ∧ ∃ q, ∀ i, track w i = q := by
  apply spectral_bound hn _ (cycle_test (by omega) g hc hs) _ hr
  · intro x f hx
    rw [letter_act]
    exact hx _ hg
  · intro y
    rw [letter_act]
    exact Equiv.sum_comp g y

lemma bellman (hn : 2 ≤ n) (h : Finset (Fin n) → ℕ)
    (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (hd : ∀ S, 1 < S.card → ∃ f : Arrow n, (∀ T, h T ≤ h (T.image f) + 1) ∧
      h (S.image f) < h S)
    (g : Equiv.Perm (Fin n)) (hc : g.IsCycle) (hs : g.support = univ)
    (hg : ∀ T, h T ≤ h (T.image g) + 1) : h univ ≤ (n-1)^2 := by
  classical
  let L := univ.filter (fun f : Arrow n => ∀ T, h T ≤ h (T.image f) + 1)
  have reset (k : ℕ) (S : Finset (Fin n)) (hk : h S ≤ k) :
      ∃ w, valid L w ∧ (S.image (track w)).card ≤ 1 := by
    induction k generalizing S with
    | zero => exact ⟨[], by simp [valid], by simpa [track] using (hz S).mp (by omega)⟩
    | succ k ih =>
      by_cases hS : 1 < S.card
      · obtain ⟨f,hf,hlt⟩ := hd S hS
        obtain ⟨w,hw,hs'⟩ := ih _ (by omega : h (S.image f) ≤ k)
        exact ⟨f :: w, valid_cons.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,hw⟩,
          by simpa [track, image_image] using hs'⟩
      · exact ⟨[], by simp [valid], by simp [track, Nat.le_of_not_lt hS]⟩
  have hr : Sync L := by
    obtain ⟨w,hw,hc'⟩ := reset (h univ) univ le_rfl
    let a : Fin n := ⟨0,by omega⟩
    exact ⟨w,hw,track w a,fun i => card_le_one.mp hc'
      _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ a))⟩
  have low (w) (hw : valid L w) (S) : h S ≤ h (S.image (track w)) + w.length := by
    induction w generalizing S with
    | nil => simp [track]
    | cons f w ih =>
      obtain ⟨hf,hw⟩ := valid_cons.mp hw
      have h₁ := (mem_filter.mp hf).2 S
      have h₂ := ih hw (S.image f)
      rw [track, ← image_image, List.length_cons]
      omega
  have gmem : (g : Arrow n) ∈ L := mem_filter.mpr ⟨mem_univ _,hg⟩
  obtain ⟨w,hw,hl,q,hq⟩ := circular_bound hn g hc hs gmem hr
  have h₀ : h (univ.image (track w)) = 0 := (hz _).mpr (by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact (hq i).trans (hq j).symm)
  have hu := low w hw univ
  omega

end CernySpectrum
end

noncomputable section
namespace CernySpectrum
open Finset Matrix
variable {n : ℕ}

/-- It suffices to check the column sums and characteristic polynomial
of a nonnegative sum of letter matrices. Weights may vanish even on
letters that are indispensable for synchronization. -/
theorem weighted_bound {L : Finset (Arrow n)} {B : Mat n} (hn : 2 ≤ n)
    (w : Arrow n → ℝ) (hw : ∀ g ∈ L, 0 ≤ w g)
    (hb : B = ∑ g ∈ L, (w g) • letter g)
    (hcol : ∀ j, ∑ i, B i j = 1) (ht : PositiveTails B) (hr : Sync L) :
    ∃ u, valid L u ∧ u.length ≤ (n-1)^2 ∧ ∃ q, ∀ i, track u i = q := by
  apply spectral_bound hn _ ht _ hr
  · intro x f hx
    rw [hb, Matrix.sum_mulVec]
    simp only [mass, Function.comp_apply, Finset.sum_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, letter_act]
    rw [sum_comm]
    exact sum_nonneg fun g hg => by rw [← mul_sum]; exact mul_nonneg (hw g hg) (hx g hg)
  · intro x
    simp only [mass, Matrix.mulVec, dotProduct]
    rw [sum_comm]
    simp_rw [← sum_mul, hcol, one_mul]

end CernySpectrum
end

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R1.H2 := by
  intro n hn h hz _ _ hd _ hcyc _
  obtain ⟨g,hc,hs,hg⟩ := hcyc
  exact CernySpectrum.bellman (by omega) h hz hd g hc hs hg
