import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R4.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R4.H2.R1.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := delta |V|^3 triangles of a graph E on V give eta |V|^6 injective labelled octahedra
-- (two vertices in each of three parts, all twelve cross pairs adjacent).
-- Proof: three Cauchy-Schwarz steps give at least delta^8 n^6 six-tuples (a1,a2,b1,b2,c1,c2) with all
-- eight triples (a_i,b_j,c_k) triangles; each such triple supplies the three edges. Tuples with a
-- repeated entry are at most 30 n^5 (fix the repeated pair, the tuple is determined by the other
-- five entries), which is at most half of delta^8 n^6 once n >= 60 / delta^8. eta = delta^8 / 2.

open EuclideanGeometry
open scoped Classical

namespace OMA.E2BX

lemma cs {ι κ : Type} (s : Finset ι) (t : Finset κ) (h : ι → κ → ℝ) :
    (∑ j ∈ t, ∑ i ∈ s, h i j) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, ∑ j1 ∈ t, ∑ j2 ∈ t, h i j1 * h i j2 := by
  rw [Finset.sum_comm]
  have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ∑ j ∈ t, h i j)
  refine this.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sq, Finset.sum_mul_sum]

lemma arith (n F X1 X2 X3 C d : ℝ) (hn : 0 ≤ n) (hd : 0 < d) (hC : 0 ≤ C) (hF : d * n ^ 3 ≤ F)
    (h1 : F ^ 2 ≤ (n * n) * X1) (h2 : X1 ^ 2 ≤ (n * (n * n)) * X2)
    (h3 : X2 ^ 2 ≤ ((n * n) * (n * n)) * X3) (h4 : X3 ≤ C) : d ^ 8 * n ^ 6 ≤ C := by
  rcases hn.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hC
  · have e1 : d ^ 2 * n ^ 4 ≤ X1 := by
      have : (d * n ^ 3) ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ (by positivity) hF 2
      have h' : n ^ 2 * (d ^ 2 * n ^ 4) ≤ n ^ 2 * X1 := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    have e2 : d ^ 4 * n ^ 5 ≤ X2 := by
      have : (d ^ 2 * n ^ 4) ^ 2 ≤ X1 ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
      have h' : n ^ 3 * (d ^ 4 * n ^ 5) ≤ n ^ 3 * X2 := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    have e3 : d ^ 8 * n ^ 6 ≤ X3 := by
      have : (d ^ 4 * n ^ 5) ^ 2 ≤ X2 ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
      have h' : n ^ 4 * (d ^ 8 * n ^ 6) ≤ n ^ 4 * X3 := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    linarith

lemma box {P : Type} (S : Finset P) (F : Finset (P × P × P)) (d : ℝ) (hd : 0 < d)
    (hF : F ⊆ S ×ˢ S ×ˢ S) (hcard : d * (S.card : ℝ) ^ 3 ≤ (F.card : ℝ)) :
    d ^ 8 * (S.card : ℝ) ^ 6 ≤
    ((((S ×ˢ S) ×ˢ (S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q =>
      ∀ a ∈ ({q.1.1, q.1.2} : Finset P),
      ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset P),
      ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset P), (a, b, c) ∈ F)).card : ℝ) := by
  let f : P → P → P → ℝ := fun a b c => if (a, b, c) ∈ F then 1 else 0
  have h0 : (F.card : ℝ) = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f a b c := by
    have hFe : (S ×ˢ S ×ˢ S).filter (fun x => x ∈ F) = F :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hF)
    have := Finset.sum_boole (R := ℝ) (fun x => x ∈ F) (S ×ˢ S ×ˢ S)
    rw [hFe] at this
    rw [← this]
    simp only [Finset.sum_product, f]
    all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have c1 := OMA.E2BX.cs (S ×ˢ S) S (fun x a => f a x.1 x.2)
  have c2 := OMA.E2BX.cs (S ×ˢ (S ×ˢ S)) S (fun x b => f x.2.1 b x.1 * f x.2.2 b x.1)
  have c3 := OMA.E2BX.cs ((S ×ˢ S) ×ˢ (S ×ˢ S)) S (fun x c =>
    (f x.1.1 x.2.1 c * f x.1.2 x.2.1 c) * (f x.1.1 x.2.2 c * f x.1.2 x.2.2 c))
  simp only [Finset.sum_product, Finset.card_product, Nat.cast_mul] at c1 c2 c3
  rw [← h0] at c1
  have h4 : (∑ a1 ∈ S, ∑ a2 ∈ S, ∑ b1 ∈ S, ∑ b2 ∈ S, ∑ c1 ∈ S, ∑ c2 ∈ S,
      (f a1 b1 c1 * f a2 b1 c1 * (f a1 b2 c1 * f a2 b2 c1)) *
        (f a1 b1 c2 * f a2 b1 c2 * (f a1 b2 c2 * f a2 b2 c2))) ≤
      ((((S ×ˢ S) ×ˢ (S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q =>
        ∀ a ∈ ({q.1.1, q.1.2} : Finset P),
        ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset P),
        ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset P), (a, b, c) ∈ F)).card : ℝ) := by
    rw [← Finset.sum_boole]
    simp only [Finset.sum_product]
    gcongr with a1 _ a2 _ b1 _ b2 _ c1 _ c2 _
    split_ifs with hc
    · have hall : ∀ a b c, (a = a1 ∨ a = a2) → (b = b1 ∨ b = b2) → (c = c1 ∨ c = c2) → f a b c = 1 := by
        intro a b c ha hb hcc
        have : (a, b, c) ∈ F := hc a (by rcases ha with rfl | rfl <;> simp) b
          (by rcases hb with rfl | rfl <;> simp) c (by rcases hcc with rfl | rfl <;> simp)
        simp [f, this]
      rw [hall a1 b1 c1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        hall a2 b1 c1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hall a1 b2 c1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
        hall a2 b2 c1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hall a1 b1 c2 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hall a2 b1 c2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
        hall a1 b2 c2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
        hall a2 b2 c2 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
      norm_num
    · push Not at hc
      obtain ⟨a, ha, b, hb, c, hcc, hnot⟩ := hc
      have hz : f a b c = 0 := by simp [f, hnot]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hcc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hcc with rfl | rfl <;>
        simp [hz]
  exact OMA.E2BX.arith (S.card : ℝ) _ _ _ _ _ d (by positivity) hd (by positivity)
    hcard c1 c2 c3 h4

lemma pair_eq {P : Type} (V : Finset P) (i j : Fin 3 × Fin 2) (hij : i ≠ j) :
    ((Fintype.piFinset (fun _ : Fin 3 × Fin 2 => V)).filter (fun h => h i = h j)).card ≤
      V.card ^ 5 := by
  have hc : Fintype.card {k : Fin 3 × Fin 2 // k ≠ j} = 5 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  calc _ ≤ (Fintype.piFinset (fun _ : {k : Fin 3 × Fin 2 // k ≠ j} => V)).card := by
        apply Finset.card_le_card_of_injOn (fun h k => h k.1)
        · intro h hh
          have hh' := (Finset.mem_filter.mp hh).1
          rw [Fintype.mem_piFinset] at hh'
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          exact fun k => hh' k.1
        · intro h hh h' hh' e
          have e1 := (Finset.mem_filter.mp hh).2
          have e2 := (Finset.mem_filter.mp hh').2
          funext k
          by_cases hk : k = j
          · subst hk
            have := congrFun e ⟨i, hij⟩
            simp only at this
            rw [← e1, ← e2, this]
          · exact congrFun e ⟨k, hk⟩
    _ = V.card ^ 5 := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hc]

lemma non_inj {P : Type} (V : Finset P) :
    ((Fintype.piFinset (fun _ : Fin 3 × Fin 2 => V)).filter
      (fun h => ¬ Function.Injective h)).card ≤ 30 * V.card ^ 5 := by
  have hsub : (Fintype.piFinset (fun _ : Fin 3 × Fin 2 => V)).filter
      (fun h => ¬ Function.Injective h) ⊆
      (Finset.univ : Finset (Fin 3 × Fin 2)).offDiag.biUnion (fun ij =>
        (Fintype.piFinset (fun _ : Fin 3 × Fin 2 => V)).filter (fun h => h ij.1 = h ij.2)) := by
    intro h hh
    obtain ⟨hmem, hni⟩ := Finset.mem_filter.mp hh
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, Finset.mem_filter.mpr ⟨hmem, hab⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin 3 × Fin 2)).offDiag,
          ((Fintype.piFinset (fun _ : Fin 3 × Fin 2 => V)).filter
            (fun h => h ij.1 = h ij.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin 3 × Fin 2)).offDiag, V.card ^ 5 :=
        Finset.sum_le_sum (fun ij hij => pair_eq V ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2)
    _ = 30 * V.card ^ 5 := by
        rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, smul_eq_mul]
        simp

end OMA.E2BX

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro δ hδ
  refine ⟨δ ^ 8 / 2, by positivity, ⌈60 / δ ^ 8⌉₊, ?_⟩
  intro P V T E hN hT hδT
  let F : Finset (P × P × P) := (V ×ˢ V ×ˢ V).filter (fun z => z ∈ T)
  have hFT : (F : Set (P × P × P)) = T := by
    ext z
    simp only [F, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨h1, h2, h3, -⟩ := hT z h
      exact ⟨⟨h1, h2, h3⟩, h⟩
  have hFcard : (F.card : ℝ) = T.ncard := by
    rw [← hFT, Set.ncard_coe_finset]
  have hbox := OMA.E2BX.box V F δ hδ (Finset.filter_subset _ _) (by rw [hFcard]; exact hδT)
  let Oct := ((V ×ˢ V) ×ˢ (V ×ˢ V) ×ˢ (V ×ˢ V)).filter (fun q =>
      ∀ a ∈ ({q.1.1, q.1.2} : Finset P),
      ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset P),
      ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset P), (a, b, c) ∈ F)
  let ψ : (P × P) × (P × P) × (P × P) → Fin 3 → Fin 2 → P := fun q =>
    ![![q.1.1, q.1.2], ![q.2.1.1, q.2.1.2], ![q.2.2.1, q.2.2.2]]
  have hψinj : ∀ q q', Function.uncurry (ψ q) = Function.uncurry (ψ q') → q = q' := by
    intro q q' h
    have e00 := congrFun h (0, 0)
    have e01 := congrFun h (0, 1)
    have e10 := congrFun h (1, 0)
    have e11 := congrFun h (1, 1)
    have e20 := congrFun h (2, 0)
    have e21 := congrFun h (2, 1)
    simp [ψ, Function.uncurry] at e00 e01 e10 e11 e20 e21
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := q
    obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', c2'⟩⟩ := q'
    simp only at e00 e01 e10 e11 e20 e21
    subst e00 e01 e10 e11 e20 e21
    rfl
  have hOctV : ∀ q ∈ Oct, ∀ i j, ψ q i j ∈ V := by
    intro q hq i j
    have hm := (Finset.mem_filter.mp hq).1
    simp only [Finset.mem_product] at hm
    fin_cases i <;> fin_cases j <;> simp [ψ, hm]
  let Deg := Oct.filter (fun q => ¬ Function.Injective (Function.uncurry (ψ q)))
  let Inj := Oct.filter (fun q => Function.Injective (Function.uncurry (ψ q)))
  have hsplit : Oct.card = Inj.card + Deg.card := (Finset.card_filter_add_card_filter_not _).symm
  have hDeg : Deg.card ≤ 30 * V.card ^ 5 := by
    refine le_trans ?_ (OMA.E2BX.non_inj V)
    apply Finset.card_le_card_of_injOn (fun q => Function.uncurry (ψ q))
    · intro q hq
      obtain ⟨hqO, hni⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨?_, hni⟩
      rw [Fintype.mem_piFinset]
      intro ij
      exact hOctV q hqO ij.1 ij.2
    · intro q _ q' _ h
      exact hψinj q q' h
  let Tgt : Set (Fin 3 → Fin 2 → P) := {f : Fin 3 → Fin 2 → P |
    Function.Injective (Function.uncurry f) ∧ (∀ i j, f i j ∈ V) ∧ ∀ i j k, E (f i j) (f (i + 1) k)}
  have hTgtfin : Tgt.Finite := by
    apply (Finset.finite_toSet (Fintype.piFinset (fun _ : Fin 3 =>
      Fintype.piFinset (fun _ : Fin 2 => V)))).subset
    intro f hf
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Fintype.mem_piFinset]
    exact fun j => hf.2.1 i j
  have hInj : Inj.card ≤ Tgt.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn ψ ?_ ?_ hTgtfin
    · intro q hq
      rw [Finset.mem_coe] at hq
      obtain ⟨hqO, hinj⟩ := Finset.mem_filter.mp hq
      have hc := (Finset.mem_filter.mp hqO).2
      have tri : ∀ a ∈ ({q.1.1, q.1.2} : Finset P), ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset P),
          ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset P), E a b ∧ E b c ∧ E c a := by
        intro a ha b hb c hc'
        have hF := hc a ha b hb c hc'
        have hTm : (a, b, c) ∈ T := (Finset.mem_filter.mp hF).2
        obtain ⟨-, -, -, h1, h2, h3⟩ := hT _ hTm
        exact ⟨h1, h2, h3⟩
      refine ⟨hinj, hOctV q hqO, ?_⟩
      intro i j k
      have ha1 : q.1.1 ∈ ({q.1.1, q.1.2} : Finset P) := by simp
      have ha2 : q.1.2 ∈ ({q.1.1, q.1.2} : Finset P) := by simp
      have hb1 : q.2.1.1 ∈ ({q.2.1.1, q.2.1.2} : Finset P) := by simp
      have hb2 : q.2.1.2 ∈ ({q.2.1.1, q.2.1.2} : Finset P) := by simp
      have hc1 : q.2.2.1 ∈ ({q.2.2.1, q.2.2.2} : Finset P) := by simp
      have hc2 : q.2.2.2 ∈ ({q.2.2.1, q.2.2.2} : Finset P) := by simp
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ψ]
      all_goals first
        | exact (tri _ ha1 _ hb1 _ hc1).1
        | exact (tri _ ha1 _ hb1 _ hc1).2.1
        | exact (tri _ ha1 _ hb1 _ hc1).2.2
        | exact (tri _ ha1 _ hb1 _ hc2).1
        | exact (tri _ ha1 _ hb1 _ hc2).2.1
        | exact (tri _ ha1 _ hb1 _ hc2).2.2
        | exact (tri _ ha1 _ hb2 _ hc1).1
        | exact (tri _ ha1 _ hb2 _ hc1).2.1
        | exact (tri _ ha1 _ hb2 _ hc1).2.2
        | exact (tri _ ha1 _ hb2 _ hc2).1
        | exact (tri _ ha1 _ hb2 _ hc2).2.1
        | exact (tri _ ha1 _ hb2 _ hc2).2.2
        | exact (tri _ ha2 _ hb1 _ hc1).1
        | exact (tri _ ha2 _ hb1 _ hc1).2.1
        | exact (tri _ ha2 _ hb1 _ hc1).2.2
        | exact (tri _ ha2 _ hb1 _ hc2).1
        | exact (tri _ ha2 _ hb1 _ hc2).2.1
        | exact (tri _ ha2 _ hb1 _ hc2).2.2
        | exact (tri _ ha2 _ hb2 _ hc1).1
        | exact (tri _ ha2 _ hb2 _ hc1).2.1
        | exact (tri _ ha2 _ hb2 _ hc1).2.2
        | exact (tri _ ha2 _ hb2 _ hc2).1
        | exact (tri _ ha2 _ hb2 _ hc2).2.1
        | exact (tri _ ha2 _ hb2 _ hc2).2.2
    · intro q _ q' _ h
      exact hψinj q q' (by rw [h])
  have hn : (60 : ℝ) / δ ^ 8 ≤ V.card := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hnpos : (0 : ℝ) < V.card := lt_of_lt_of_le (by positivity) hn
  have h60 : (60 : ℝ) ≤ δ ^ 8 * V.card := by
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  have hOct : (Oct.card : ℝ) ≤ Tgt.ncard + 30 * (V.card : ℝ) ^ 5 := by
    rw [hsplit]
    push_cast
    have a1 : (Inj.card : ℝ) ≤ Tgt.ncard := by exact_mod_cast hInj
    have a2 : (Deg.card : ℝ) ≤ 30 * (V.card : ℝ) ^ 5 := by exact_mod_cast hDeg
    linarith
  have hb : δ ^ 8 * (V.card : ℝ) ^ 6 ≤ Oct.card := hbox
  have h30 : 30 * (V.card : ℝ) ^ 5 ≤ δ ^ 8 / 2 * (V.card : ℝ) ^ 6 := by
    have : (V.card : ℝ) ^ 6 = V.card * (V.card : ℝ) ^ 5 := by ring
    rw [this]
    have h5 : (0 : ℝ) ≤ (V.card : ℝ) ^ 5 := by positivity
    nlinarith
  show δ ^ 8 / 2 * (V.card : ℝ) ^ 6 ≤ (Tgt.ncard : ℝ)
  linarith
