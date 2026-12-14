import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-!
Separate the two supersaturation inputs for triple expansions. Each counts
injective branch assignments in the hypergraph of triples with at least
three witnesses. A first-moment estimate truncates their codegrees, then a
finite counting lemma supplies disjoint private witnesses. The degree
truncation and both counting estimates apply to arbitrary triple systems.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713TripleCount

/-- Fix a witness. The three coordinates on its triple must lie among its
neighbors, while all remaining coordinates are arbitrary. -/
private lemma at_witness {s n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin s))
    (he : e.card = 3) (v : Fin n) :
    (univ.filter (fun f : Fin s → Fin n => ∀ i ∈ e, G.Adj (f i) v)).card =
      (G.degree v)^3*n^(s-3) := by
  let N (i : Fin s) := if i ∈ e then G.neighborFinset v else univ
  have eq : univ.filter (fun f : Fin s → Fin n => ∀ i ∈ e, G.Adj (f i) v) = Fintype.piFinset N := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ e
      · simpa [N,hi] using (h i hi).symm
      · simp [N,hi]
    · intro h i hi
      have hi' : G.Adj v (f i) := by simpa [N,hi] using h i
      exact hi'.symm
  rw [eq,Fintype.card_piFinset]
  have per (i : Fin s) : (N i).card = if i ∈ e then G.degree v else n := by
    by_cases h : i ∈ e <;> simp [N,h]
  simp_rw [per]
  rw [prod_ite,filter_mem_eq_inter,← sdiff_eq_filter]
  simp [card_sdiff_of_subset (subset_univ e),he]

private lemma tuple_mass {s n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin s)) (he : e.card = 3) :
    (∑ f : Fin s → Fin n, (univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)).card) =
      n^(s-3)*∑ v, (G.degree v)^3 := by
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← card_filter,mul_comm]
  exact at_witness G e he v

/-- A positive density of copies with at least three witnesses per triple
retains half its density after imposing a fixed upper codegree cutoff. -/
lemma bounded_tuples (s k C : ℕ) :
    ∃ L : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop),
      (∀ e, P e → e.card = 3) → (∑ v, (G.degree v)^3) ≤ C*n^3 →
      ∀ U : Finset (Fin s → Fin n), n^s ≤ k*U.card →
      (∀ f ∈ U, Function.Injective f ∧ ∀ e, P e →
        3 ≤ (univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)).card) →
      ∃ A : Finset (Fin s → Fin n), n^s ≤ (2*k)*A.card ∧
        ∀ f ∈ A, Function.Injective f ∧
          ∀ e, P e → let W := univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)
                     3 ≤ W.card ∧ W.card ≤ L := by
  let M := 2^s*C
  let L := 2*k*M+1
  refine ⟨L,?_⟩
  intro n G P trip mom U many good
  let E := (univ : Finset (Finset (Fin s))).filter P
  let W (f : Fin s → Fin n) (e : Finset (Fin s)) := univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)
  let bad (e : Finset (Fin s)) := univ.filter (fun f : Fin s → Fin n => L < (W f e).card)
  let union := E.biUnion bad
  have each (e) (he : e ∈ E) : L*(bad e).card ≤ C*n^s := by
    have t := trip e (mem_filter.mp he).2
    have se : 3 ≤ s := by simpa [t] using card_le_univ e
    calc _ = ∑ _f ∈ bad e, L := by simp [mul_comm]
         _ ≤ ∑ f ∈ bad e, (W f e).card := sum_le_sum (fun f hf => ((mem_filter.mp hf).2 : L < (W f e).card).le)
         _ ≤ ∑ f, (W f e).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
         _ = n^(s-3)*∑ v, (G.degree v)^3 := tuple_mass G e t
         _ ≤ n^(s-3)*(C*n^3) := Nat.mul_le_mul_left _ mom
         _ = _ := by calc _ = C*(n^(s-3)*n^3) := by ring
                     _ = _ := by rw [← pow_add,Nat.sub_add_cancel se]
  have mass : L*union.card ≤ M*n^s := by
    calc _ ≤ L*∑ e ∈ E, (bad e).card := Nat.mul_le_mul_left _ card_biUnion_le
         _ = ∑ e ∈ E, L*(bad e).card := mul_sum ..
         _ ≤ ∑ _e ∈ E, C*n^s := sum_le_sum each
         _ ≤ _ := by
           have cardE : E.card ≤ 2^s := by simpa using card_le_univ E
           simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,M,mul_assoc] using Nat.mul_le_mul_right (C*n^s) cardE
  let A := U \ union
  have cut : 2*k*union.card ≤ n^s := by
    by_cases h : 0<M
    · refine Nat.le_of_mul_le_mul_right ?_ h
      calc _ ≤ L*union.card := by
             dsimp only [L]
             rw [add_mul]; nlinarith only [Nat.zero_le union.card]
           _ ≤ M*n^s := mass
           _ = _ := mul_comm ..
    · have zero : M=0 := by omega
      simp [L,zero] at mass
      simp [mass]
  refine ⟨A,?_,?_⟩
  · have parts : U.card ≤ A.card+union.card := by
      have := le_card_sdiff union U
      dsimp only [A]
      omega
    have times := Nat.mul_le_mul_left k parts
    nlinarith only [times,many,cut]
  · intro f hf
    obtain ⟨hU,hout⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨inj,low⟩ := good f hU
    refine ⟨inj,fun e he => ⟨low e he,?_⟩⟩
    exact le_of_not_gt (fun hh => hout (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,
      mem_filter.mpr ⟨mem_univ _,hh⟩⟩))

lemma cap_moment (Λ : ℝ) (hΛ : 0<Λ) (n : ℕ) (G : SimpleGraph (Fin n))
    (hd : ∀ v, (G.degree v:ℝ) ≤ Λ*(n:ℝ)^(2/3:ℝ)) :
    (∑ v, (G.degree v)^3) ≤ ⌈Λ^3⌉₊*n^3 := by
  have powN : ((n:ℝ)^(2/3:ℝ))^3=(n:ℝ)^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have per (v) : (G.degree v:ℝ)^3 ≤ (⌈Λ^3⌉₊:ℝ)*(n:ℝ)^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (hd v) 3
    rw [mul_pow,powN] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
  have sum := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin n))) => per v)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have total : (∑ v, (G.degree v:ℝ)^3) ≤ (⌈Λ^3⌉₊:ℝ)*(n:ℝ)^3 := by linarith only [sum]
  exact_mod_cast total

end E713TripleCount

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

/-- Degree truncation for any fixed triple system. -/
def H1 : Prop := ∀ (s : ℕ) (P : Finset (Fin s) → Prop), (∀ e, P e → e.card=3) →
    ∀ η : ℝ, 0<η → ∃ Λ : ℝ, 0<Λ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ v, (H.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) ∧
      2*(G.edgeFinset.card : ℝ) ≤ 2*(H.edgeFinset.card : ℝ) + η*(n : ℝ)^(5/3 : ℝ)

/-- Positive density of mixed branch assignments in a capped host. -/
def H2 : Prop := ∀ (s : ℕ) (b : Fin s → Bool) (η Λ : ℝ), 0 < η → 0 < Λ →
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧ ∀ f ∈ U, Function.Injective f ∧
      ∀ e : Finset (Fin s), (e.card=3 ∧ (∃ i ∈ e, b i=true) ∧ ∃ i ∈ e, b i=false) →
        3 ≤ (univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)).card

/-- Finite witness separation, allowing triples to overlap in a pair. -/
def H3 : Prop := ∀ (s n : ℕ) (G : SimpleGraph (Fin n)) (P : Finset (Fin s) → Prop),
    (∀ e, P e → e.card = 3) → ∀ D L : ℕ, (∀ v, G.degree v ≤ D) → ∀ U : Finset (Fin s → Fin n),
    (∀ f ∈ U, Function.Injective f ∧ ∀ e, P e →
      let W := univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)
      3 ≤ W.card ∧ W.card ≤ L) →
    (2^s*s)*n^(s-1)*(L*(D+1)) < U.card → (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) ⊑ G

/-- Positive density of ordered branch assignments for the prescribed
three-colouring of pairs. -/
def H4 : Prop := ∀ (s : ℕ) (q : Fin s → Fin s → Fin 3) (η Λ : ℝ), 0 < η → 0 < Λ →
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧ ∀ f ∈ U, Function.Injective f ∧
      ∀ e : Finset (Fin s), (e.card=3 ∧ (∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)) →
        3 ≤ (univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)).card

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro trim mixed separate ordered s c ε he
  let P := fun e : Finset (Fin s) => e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)
  have trip (e) (h : P e) : e.card=3 := h.1
  obtain ⟨Λ,hΛ,cap⟩ := trim s P trip (ε/2) (by positivity)
  have density : ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+ε/2)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧ ∀ f ∈ U, Function.Injective f ∧
      ∀ e : Finset (Fin s), (P e) →
        3 ≤ (univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)).card := by
    dsimp only [P]
    cases c with
    | inl b => simpa only [Sum.elim_inl] using mixed s b (ε/2) Λ (by positivity) hΛ
    | inr q => simpa only [Sum.elim_inr] using ordered s q (ε/2) Λ (by positivity) hΛ
  obtain ⟨j,many⟩ := density
  obtain ⟨L,thin⟩ := E713TripleCount.bounded_tuples s j ⌈Λ^3⌉₊
  let k := 2*j
  let C := 2^s*s*L*k
  let z (n : ℕ) := (n:ℝ)^(1/3:ℝ)
  have top : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [many,top.eventually_ge_atTop 1,top.eventually_gt_atTop ((C:ℝ)*(Λ+2)),eventually_ge_atTop 1]
    with n hn z1 zC n1
  let D := ⌈Λ*(z n)^2⌉₊
  have z2 : (z n)^2 = (n:ℝ)^(2/3:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have z3 : (z n)^3 = (n:ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have cut : C*(D+1)<n := by
    have capD := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Λ*(z n)^2)).le
    change (D:ℝ) ≤ _ at capD
    have one := one_le_pow₀ z1 (n := 2)
    have lo : (D:ℝ)+1 ≤ (Λ+2)*(z n)^2 := by linarith
    have lt := mul_lt_mul_of_pos_right zC (sq_pos_of_pos (by linarith : 0<z n))
    have mult := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) C)
    have res : (C:ℝ)*((D:ℝ)+1)<n := by rw [← z3]; nlinarith only [lt,mult]
    exact_mod_cast res
  let F := SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)
  change (extremalNumber n F : ℝ) ≤ _
  have pos : 0 ≤ (1+ε)*(1/2:ℝ)*(n:ℝ)^(5/3:ℝ) := by positivity
  suffices bound : ∀ (G : SimpleGraph (Fin n)), F.Free G →
        (G.edgeFinset.card : ℝ) ≤ (1+ε)*(1/2:ℝ)*(n:ℝ)^(5/3:ℝ) by
    simpa only [Fintype.card_fin] using (extremalNumber_le_iff_of_nonneg (V := Fin n) F pos).mpr
      (fun {G} _ hf => by convert! bound G hf using 1 <;> congr!)
  intro G free
  by_contra! excess
  obtain ⟨H,sub,hd,loss⟩ := cap n G free
  have hfree : F.Free H := fun h => free (h.trans (IsContained.of_le sub))
  have dense : (1+ε/2)*(n:ℝ)^(5/3:ℝ)<2*(H.edgeFinset.card:ℝ) := by linarith only [loss,excess]
  obtain ⟨U₀,size,plentiful⟩ := hn H (fun embed => hfree ((E713Class.expansion_mono P (fun e => e.card = 3) (fun _ h => h.1)).trans embed)) hd dense
  obtain ⟨U,num,good⟩ := thin n H P trip (E713TripleCount.cap_moment Λ hΛ n H hd) U₀ size plentiful
  have capN (v) : H.degree v ≤ D := by
    have lo := hd v
    rw [← z2] at lo
    exact_mod_cast lo.trans (Nat.le_ceil _)
  apply hfree
  apply separate s n H P (fun _ h => h.1) D L capN U good
  suffices small : k*((2^s*s)*n^(s-1)*(L*(D+1))) < n^s by
    by_contra! ge
    exact (Nat.not_lt_of_ge (num.trans (Nat.mul_le_mul_left k ge))) small
  cases s with
  | zero => simp
  | succ t =>
    have posN : 0 < n^t := pow_pos (by omega) _
    have m := Nat.mul_lt_mul_of_pos_right cut posN
    dsimp only [C] at m
    simpa only [Nat.succ_sub_one,pow_succ n,mul_comm,mul_left_comm,mul_assoc] using m

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
