import OMAReductions.R_oeis_a045761_R1


-- Step oeis-a045761.R1.H1: hypothesis H1 of reduction oeis-a045761.R1.
-- The body below is the merged root proof proofs/oeis-a045761.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a045761_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-! Proof for Jean-François Alcover’s A045761/A268107 conjecture; sequence by James Boudinot,
threshold due to Michael Somos, statement formalized by @jsnider3. Proof by Hermes. -/
open Polynomial Filter Finset
open OMA.S_oeis_a045761
namespace A45761Proof
noncomputable def E (j : ℕ) := P (2*j)
noncomputable def D (j : ℕ) := P (2*j+1)
lemma e0 : E 0 = 0 := by simp [E,P]
lemma d0 : D 0 = X := by simp [D,P]
lemma es (j : ℕ) : E (j+1) = D j + E j := by
  unfold E D; rw [Nat.mul_succ,P]; simp
lemma ds (j : ℕ) : D (j+1) = E (j+1) * D j := by
  unfold D E
  rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,P]
  simp [Nat.mul_succ, Nat.add_mod]
lemma divis (j : ℕ) : (X : ℕ[X]) ∣ E j ∧ (X : ℕ[X]) ^ (j+1) ∣ D j := by
  induction j with
  | zero => simp [e0,d0]
  | succ j ih =>
    have hd : (X : ℕ[X]) ∣ D j := (dvd_pow_self X (by omega : j+1 ≠ 0)).trans ih.2
    have he := dvd_add hd ih.1
    rw [← es] at he
    exact ⟨he, by rw [ds,pow_succ, mul_comm (X^_)]; exact mul_dvd_mul he ih.2⟩
lemma stable (m j : ℕ) (hj : m ≤ j) : (E j).coeff m = (E m).coeff m := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => simp [es, Polynomial.X_pow_dvd_iff.mp (divis j).2 m (by omega),ih]
lemma coefA (m : ℕ) : a m = (E m).coeff m := by
  unfold a
  rw [show 2*m+4 = 2*(m+2) by omega]; exact stable _ _ (by omega)
lemma monoC (m : ℕ) : Monotone (fun j => (E j).coeff m) := by
  apply monotone_nat_of_le_succ; intro j; simp [es]
lemma cle (j m : ℕ) : (E j).coeff m ≤ a m := by
  rw [coefA]; rcases le_total j m with h|h
  · exact monoC m h
  · exact (stable m j h).le
end A45761Proof
open Polynomial Filter Finset
open OMA.S_oeis_a045761
namespace A45761Proof
noncomputable def V (x : ℝ) (j : ℕ) := (E j).eval₂ (Nat.castRingHom ℝ) x
noncomputable def W (x : ℝ) (j : ℕ) := (D j).eval₂ (Nat.castRingHom ℝ) x
lemma v0 (x : ℝ) : V x 0 = 0 := by simp [V,e0]
lemma w0 (x : ℝ) : W x 0 = x := by simp [W,d0]
lemma vs (x : ℝ) (j : ℕ) : V x (j+1) = W x j + V x j := by simp [V,W,es]
lemma ws (x : ℝ) (j : ℕ) : W x (j+1) = V x (j+1) * W x j := by simp [V,W,ds,eval₂_mul]
lemma vpos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 ≤ V x j ∧ 0 < W x j := by
  induction j with
  | zero => simp [v0,w0,hx]
  | succ j ih => rw [ws,vs]; exact ⟨by linarith [ih.1,ih.2], mul_pos (by linarith [ih.1,ih.2]) ih.2⟩
lemma vm {x : ℝ} (hx : 0 < x) : Monotone (V x) := by
  apply monotone_nat_of_le_succ; intro j; rw [vs]; linarith [(vpos hx j).2]
lemma hv (x : ℝ) (j : ℕ) : h x j = V x j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [h,v0]
  | one => rw [show 1 = 0+1 by rfl,vs,w0,v0]; simp [h]
  | more j ih ih' => rw [h,ih,ih',vs x (j+1),ws,vs]; ring
lemma sep {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (j : ℕ) :
    V x (j+1) + (y-x) ≤ V y (j+1) ∧ W x j ≤ W y j := by
  induction j with
  | zero => simp [vs,v0,w0,hxy]
  | succ j ih =>
    have hw : W x (j+1) ≤ W y (j+1) := by
      rw [ws,ws]; exact mul_le_mul (by linarith [ih.1]) ih.2 (vpos hx j).2.le (vpos (lt_of_lt_of_le hx hxy) _).1
    exact ⟨by rw [vs x (j+1),vs y (j+1)]; linarith [ih.1],hw⟩
lemma bounded_le_one {x : ℝ} (hx : 0 < x) (hb : BddAbove (Set.range (V x))) (j : ℕ) : V x j ≤ 1 := by
  by_contra! hj
  have lim := tendsto_atTop_ciSup (vm hx) hb
  have limW : Tendsto (W x) atTop (nhds 0) := by
    have hh := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
    simpa [Function.comp_def, vs] using hh
  have later : ∀ i ≥ j, W x j ≤ W x i := by
    intro i hi; induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      apply ih.trans; rw [ws]; have hm := vm hx (show j ≤ i+1 by omega)
      nlinarith [(vpos hx i).2, mul_nonneg (show 0 ≤ V x (i+1)-1 by linarith) (vpos hx i).2.le]
  have := ge_of_tendsto limW (eventually_atTop.2 ⟨j,later⟩); linarith [(vpos hx j).2]
end A45761Proof
open Polynomial Filter Finset
open OMA.S_oeis_a045761
namespace A45761Proof
lemma equivB {x : ℝ} (hx : 0 ≤ x) : Summable (fun m : ℕ => (a m : ℝ)*x^m) ↔ BddAbove (Set.range (V x)) := by
  constructor
  · intro hs; use ∑' m : ℕ, (a m : ℝ)*x^m
    rintro _ ⟨j,rfl⟩
    unfold V; rw [eval₂_eq_sum_range]
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cle j i) : ((E j).coeff i : ℝ) ≤ (a i : ℝ)) (pow_nonneg hx i))).trans (hs.sum_le_tsum _ (fun i _ => by positivity))
  · rintro ⟨c,hc⟩; apply summable_of_sum_range_le (fun i => by positivity) (c := c)
    intro n
    have hh := hc (Set.mem_range_self n : V x n ∈ Set.range (V x))
    apply le_trans _ hh
    let N := max n ((E n).natDegree+1)
    have hN : (E n).natDegree < N := by dsimp [N]; omega
    unfold V; rw [eval₂_eq_sum_range' _ hN]
    calc
      _ = ∑ i ∈ range n, ((E n).coeff i : ℝ)*x^i := by
        apply sum_congr rfl; intro i hi; rw [coefA, stable i n (Nat.le_of_lt (mem_range.mp hi))]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..)) (fun i _ _ => by positivity)
private def S := {x : ℝ | 0 ≤ x ∧ Summable (fun m : ℕ => (a m : ℝ)*x^m)}
lemma zeroS : (0 : ℝ) ∈ S := by
  refine ⟨le_rfl, ?_⟩; apply summable_of_ne_finset_zero (s := {0}); intro n hn; simp_all
lemma bdS : BddAbove S := by
  use 1; intro x hx; obtain ⟨hx,hs⟩ := hx
  rcases hx.eq_or_lt with rfl|hp
  · norm_num
  · simpa [vs,v0,w0] using bounded_le_one hp ((equivB hx).1 hs) 1
lemma finish : (∀ k : ℝ, 0 < k → k < radius → ∃ L : ℝ, L < 1 ∧ Tendsto (h k) atTop (nhds L)) ∧ (∀ k : ℝ, radius < k → Tendsto (h k) atTop atTop) := by
  constructor
  · intro k hk hr
    obtain ⟨y,hy,hy'⟩ := (lt_csSup_iff bdS ⟨0,zeroS⟩).1 hr
    have hby := (equivB hy.1).1 hy.2
    have hy0 := hk.trans hy'
    have bound (j : ℕ) : V k j ≤ 1-(y-k) := by
      have hs := (sep hk hy'.le j).1
      have h1 := bounded_le_one hy0 hby (j+1)
      have hm := vm hk (Nat.le_succ j); linarith
    have hb : BddAbove (Set.range (V k)) := ⟨_,Set.forall_mem_range.2 bound⟩
    refine ⟨_,lt_of_le_of_lt (ciSup_le bound) (by linarith), ?_⟩
    rw [show h k = V k by funext j; exact hv k j]; exact tendsto_atTop_ciSup (vm hk) hb
  · intro k hr
    have hk : 0 < k := lt_of_le_of_lt (le_csSup bdS zeroS) hr
    have hnb : ¬ BddAbove (Set.range (V k)) := by
      intro hb; have hmem : k ∈ S := ⟨hk.le,(equivB hk.le).2 hb⟩
      exact (not_le_of_gt hr) (le_csSup bdS hmem)
    rw [show h k = V k by funext j; exact hv k j]; apply (vm hk).tendsto_atTop_atTop
    intro b; obtain ⟨_,⟨j,rfl⟩,hj⟩ := not_bddAbove_iff.1 hnb b; exact ⟨j,hj.le⟩
end A45761Proof

theorem OMA.root : type_of% @OMA.S_oeis_a045761.main := A45761Proof.finish

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a045761_R1.H1 := OMA.root.1
