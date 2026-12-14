import OMAStatements.S_mo_120434

namespace OMA.P_mo_120434

open OMA.S_mo_120434

/-! ### 1. Basic Frobenius-Iteration and Norm Lemmas -/

private lemma frob_iter_zero (M : FrobMod) (k : ℕ) : (M.frob^[k]) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma frob_iter_add (M : FrobMod) (k : ℕ) (x y : M.carrier) :
    (M.frob^[k]) (x + y) = (M.frob^[k]) x + (M.frob^[k]) y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma frob_iter_sub (M : FrobMod) (k : ℕ) (x y : M.carrier) :
    (M.frob^[k]) (x - y) = (M.frob^[k]) x - (M.frob^[k]) y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_sub]

private lemma frob_iter_nsmul (M : FrobMod) (k n : ℕ) (x : M.carrier) :
    (M.frob^[k]) (n • x) = n • (M.frob^[k]) x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, frob_iter_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, frob_iter_add, ih]

private lemma frob_iter_mul_fix (M : FrobMod) {p : ℕ} (q : ℕ) {x : M.carrier}
    (hx : (M.frob^[p]) x = x) : (M.frob^[p * q]) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hx, ih]

private lemma frob_iter_hom {M N : FrobMod} (f : FrobHom M N) (k : ℕ) (x : M.carrier) :
    f.toAddHom ((M.frob^[k]) x) = (N.frob^[k]) (f.toAddHom x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', f.comm_frob, ih]

private lemma frob_iter_frobSubId (M : FrobMod) (k : ℕ) (x : M.carrier) :
    (M.frob^[k]) (frobSubId M x) = frobSubId M ((M.frob^[k]) x) := by
  unfold frobSubId
  rw [frob_iter_sub, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private lemma frobSubId_add (M : FrobMod) (x y : M.carrier) :
    frobSubId M (x + y) = frobSubId M x + frobSubId M y := by
  unfold frobSubId
  rw [map_add, add_sub_add_comm]

private lemma frobSubId_sub (M : FrobMod) (x y : M.carrier) :
    frobSubId M (x - y) = frobSubId M x - frobSubId M y := by
  unfold frobSubId
  rw [map_sub, sub_sub_sub_comm]

private lemma frobSubId_nsmul (M : FrobMod) (n : ℕ) (x : M.carrier) :
    frobSubId M (n • x) = n • frobSubId M x := by
  induction n with
  | zero => unfold frobSubId; rw [zero_nsmul, zero_nsmul, map_zero, sub_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, frobSubId_add, ih]

private lemma frobSubId_hom {M N : FrobMod} (f : FrobHom M N) (x : M.carrier) :
    f.toAddHom (frobSubId M x) = frobSubId N (f.toAddHom x) := by
  unfold frobSubId
  rw [map_sub, f.comm_frob]

private lemma frobNorm_add (M : FrobMod) (k : ℕ) (x y : M.carrier) :
    frobNorm M k (x + y) = frobNorm M k x + frobNorm M k y := by
  induction k with
  | zero => exact (add_zero 0).symm
  | succ k ih =>
    change frobNorm M k (x + y) + (M.frob^[k]) (x + y) =
      (frobNorm M k x + (M.frob^[k]) x) + (frobNorm M k y + (M.frob^[k]) y)
    rw [ih, frob_iter_add, add_add_add_comm]

private lemma frobNorm_sub (M : FrobMod) (k : ℕ) (x y : M.carrier) :
    frobNorm M k (x - y) = frobNorm M k x - frobNorm M k y := by
  induction k with
  | zero => exact (sub_zero 0).symm
  | succ k ih =>
    change frobNorm M k (x - y) + (M.frob^[k]) (x - y) =
      (frobNorm M k x + (M.frob^[k]) x) - (frobNorm M k y + (M.frob^[k]) y)
    rw [ih, frob_iter_sub, add_sub_add_comm]

private lemma frobNorm_nsmul (M : FrobMod) (k n : ℕ) (x : M.carrier) :
    frobNorm M k (n • x) = n • frobNorm M k x := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    induction k with
    | zero => rfl
    | succ k ih =>
      change frobNorm M k 0 + (M.frob^[k]) 0 = 0
      rw [ih, frob_iter_zero, add_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, frobNorm_add, ih]

private lemma frobNorm_frobSubId (M : FrobMod) (k : ℕ) (z : M.carrier) :
    frobNorm M k (frobSubId M z) = (M.frob^[k]) z - z := by
  induction k with
  | zero => exact (sub_self z).symm
  | succ k ih =>
    change frobNorm M k (frobSubId M z) + (M.frob^[k]) (frobSubId M z) = (M.frob^[k + 1]) z - z
    rw [ih, frob_iter_frobSubId]
    unfold frobSubId
    rw [← Function.iterate_succ_apply' M.frob k z, add_comm, sub_add_sub_cancel]

private lemma frobNorm_add_index (M : FrobMod) (a b : ℕ) (x : M.carrier) :
    frobNorm M (a + b) x = frobNorm M a x + frobNorm M b ((M.frob^[a]) x) := by
  induction b with
  | zero => exact (add_zero _).symm
  | succ b ih =>
    change frobNorm M (a + b) x + (M.frob^[a + b]) x =
      frobNorm M a x + (frobNorm M b ((M.frob^[a]) x) + (M.frob^[b]) ((M.frob^[a]) x))
    rw [ih, add_assoc, Nat.add_comm a b, Function.iterate_add_apply]

private lemma frobNorm_mul_of_fix (M : FrobMod) {r : ℕ} (m : ℕ) {x : M.carrier}
    (hx : (M.frob^[r]) x = x) : frobNorm M (r * m) x = m • frobNorm M r x := by
  induction m with
  | zero => rw [Nat.mul_zero, zero_nsmul]; rfl
  | succ m ih =>
    rw [Nat.mul_succ, frobNorm_add_index, ih, frob_iter_mul_fix M m hx, succ_nsmul]

private lemma frobNorm_hom {M N : FrobMod} (f : FrobHom M N) (k : ℕ) (x : M.carrier) :
    f.toAddHom (frobNorm M k x) = frobNorm N k (f.toAddHom x) := by
  induction k with
  | zero => exact map_zero f.toAddHom
  | succ k ih =>
    change f.toAddHom (frobNorm M k x + (M.frob^[k]) x) =
      frobNorm N k (f.toAddHom x) + (N.frob^[k]) (f.toAddHom x)
    rw [map_add, ih, frob_iter_hom]

private def qmk (M : FrobMod) (x : M.carrier) : Coinvar M :=
  Quotient.mk (coinvarSetoid M) x

private lemma coinvar_mk_nsmul (M : FrobMod) (n : ℕ) (x : M.carrier) :
    qmk M (n • x) = n • qmk M x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl

private lemma contZ1_of_tors (M : FrobMod) (x : M.carrier) (n : ℕ) (hn : 0 < n)
    (htors : n • qmk M x = 0) :
    ∃ N : ℕ, 0 < N ∧ (M.frob^[N]) x = x ∧ frobNorm M N x = 0 := by
  have hmk : qmk M (n • x) = qmk M 0 := by
    rw [coinvar_mk_nsmul]; exact htors
  rcases Quotient.exact hmk with ⟨y, hy⟩
  rw [sub_zero] at hy
  rcases M.discrete x with ⟨nx, hnx, hfx⟩
  rcases M.discrete y with ⟨ny, hny, hfy⟩
  let r := nx * ny
  have hr : 0 < r := Nat.mul_pos hnx hny
  have hrx : (M.frob^[r]) x = x := frob_iter_mul_fix M ny hfx
  have hry : (M.frob^[r]) y = y := by
    change (M.frob^[nx * ny]) y = y
    rw [Nat.mul_comm]
    exact frob_iter_mul_fix M nx hfy
  refine ⟨r * n, Nat.mul_pos hr hn, frob_iter_mul_fix M n hrx, ?_⟩
  rw [frobNorm_mul_of_fix M n hrx, ← frobNorm_nsmul, hy, frobNorm_frobSubId, hry, sub_self]

/-! ### 2. Part 1: Canonical Bijection `H^1_cont(k, M) ≃ (M_{frob})_tors` -/

private lemma part1_contH1_bij (M : FrobMod) :
    Function.Bijective (contH1ToCoinvarTors M) := by
  constructor
  · intro a b hab
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    have hq : (Quotient.mk (coinvarSetoid M) x.1 : Coinvar M) =
        Quotient.mk (coinvarSetoid M) y.1 := congrArg Subtype.val hab
    rcases Quotient.exact hq with ⟨z, hz⟩
    exact Quotient.sound ⟨z, hz⟩
  · rintro ⟨c, ⟨n, hn, hnc⟩⟩
    induction c using Quotient.ind with | _ x =>
    rcases contZ1_of_tors M x n hn hnc with ⟨N, hN, hfix, hnorm⟩
    refine ⟨Quotient.mk (contH1Setoid M) ⟨x, ⟨N, hN, hfix, hnorm⟩⟩, ?_⟩
    exact Subtype.ext rfl

/-! ### 3. Part 2: 6-Term Long Exact Sequence and Cokernel Formula -/

private lemma part2_six_term_exact (A B C : FrobMod) (ι : FrobHom A B) (π : FrobHom B C)
    (hse : ShortExactFrob ι π) :
    ∃ δ : FrobH0 C → ContH1 A,
      Function.Injective (frobH0Map ι) ∧
      (∀ y : FrobH0 B, (frobH0Map π y).1 = 0 ↔ ∃ x : FrobH0 A, frobH0Map ι x = y) ∧
      (∀ z : FrobH0 C, δ z = contH1Zero A ↔ ∃ y : FrobH0 B, frobH0Map π y = z) ∧
      (∀ a : ContH1 A, contH1Map ι a = contH1Zero B ↔ ∃ z : FrobH0 C, δ z = a) ∧
      (∀ b : ContH1 B, contH1Map π b = contH1Zero C ↔ ∃ a : ContH1 A, contH1Map ι a = b) ∧
      (IsTorsionCoinvar A → Function.Surjective (contH1Map π)) := by
  let liftB : FrobH0 C → B.carrier := fun z => Classical.choose (hse.surj z.1)
  have hliftB : ∀ z : FrobH0 C, π.toAddHom (liftB z) = z.1 :=
    fun z => Classical.choose_spec (hse.surj z.1)
  have hexA : ∀ z : FrobH0 C, ∃ a : A.carrier, ι.toAddHom a = frobSubId B (liftB z) := by
    intro z
    apply (hse.exact _).1
    rw [frobSubId_hom, hliftB z]
    unfold frobSubId
    rw [z.2, sub_self]
  let deltaA : FrobH0 C → A.carrier := fun z => Classical.choose (hexA z)
  have hdeltaA : ∀ z : FrobH0 C, ι.toAddHom (deltaA z) = frobSubId B (liftB z) :=
    fun z => Classical.choose_spec (hexA z)
  have hdeltaZ1 : ∀ z : FrobH0 C,
      ∃ N : ℕ, 0 < N ∧ (A.frob^[N]) (deltaA z) = deltaA z ∧ frobNorm A N (deltaA z) = 0 := by
    intro z
    rcases B.discrete (liftB z) with ⟨n, hn, hfn⟩
    refine ⟨n, hn, ?_, ?_⟩
    · apply hse.inj
      rw [frob_iter_hom, hdeltaA z, frob_iter_frobSubId, hfn]
    · apply hse.inj
      rw [frobNorm_hom, hdeltaA z, frobNorm_frobSubId, hfn, sub_self, map_zero]
  let δ : FrobH0 C → ContH1 A :=
    fun z => Quotient.mk (contH1Setoid A) ⟨deltaA z, hdeltaZ1 z⟩
  refine ⟨δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of H^0(ι)
    intro x₁ x₂ hx
    exact Subtype.ext (hse.inj (congrArg Subtype.val hx))
  · -- Exactness at H^0(B)
    intro y
    constructor
    · intro hy
      rcases (hse.exact y.1).1 hy with ⟨x, hx⟩
      have hxfix : A.frob x = x := by
        apply hse.inj
        rw [ι.comm_frob, hx, y.2]
      exact ⟨⟨x, hxfix⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact (hse.exact _).2 ⟨x.1, rfl⟩
  · -- Exactness at H^0(C)
    intro z
    constructor
    · intro hδ0
      rcases Quotient.exact hδ0 with ⟨u, hu⟩
      change deltaA z - 0 = frobSubId A u at hu
      rw [sub_zero] at hu
      let y' := liftB z - ι.toAddHom u
      have hy'fix : B.frob y' = y' := by
        have hsub0 : frobSubId B y' = 0 := by
          change frobSubId B (liftB z - ι.toAddHom u) = 0
          rw [frobSubId_sub, ← frobSubId_hom, ← hu, hdeltaA z, sub_self]
        unfold frobSubId at hsub0
        exact sub_eq_zero.1 hsub0
      refine ⟨⟨y', hy'fix⟩, Subtype.ext ?_⟩
      change π.toAddHom (liftB z - ι.toAddHom u) = z.1
      rw [map_sub, hliftB z, (hse.exact _).2 ⟨u, rfl⟩, sub_zero]
    · rintro ⟨y, rfl⟩
      have hdiff : π.toAddHom (liftB (frobH0Map π y) - y.1) = 0 := by
        rw [map_sub, hliftB]
        exact sub_self _
      rcases (hse.exact _).1 hdiff with ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨u, ?_⟩
      change deltaA (frobH0Map π y) - 0 = frobSubId A u
      rw [sub_zero]
      apply hse.inj
      rw [hdeltaA, frobSubId_hom, hu, frobSubId_sub]
      have hy0 : frobSubId B y.1 = 0 := by unfold frobSubId; rw [y.2, sub_self]
      rw [hy0, sub_zero]
  · -- Exactness at H^1_cont(A)
    intro a
    induction a using Quotient.ind with | _ x =>
    constructor
    · intro hι0
      rcases Quotient.exact hι0 with ⟨y, hy⟩
      change ι.toAddHom x.1 - 0 = frobSubId B y at hy
      rw [sub_zero] at hy
      have hzfix : C.frob (π.toAddHom y) = π.toAddHom y := by
        have h0 : frobSubId C (π.toAddHom y) = 0 := by
          rw [← frobSubId_hom, ← hy]
          exact (hse.exact _).2 ⟨x.1, rfl⟩
        unfold frobSubId at h0
        exact sub_eq_zero.1 h0
      let z : FrobH0 C := ⟨π.toAddHom y, hzfix⟩
      refine ⟨z, ?_⟩
      have hdiff : π.toAddHom (liftB z - y) = 0 := by
        rw [map_sub, hliftB z]
        exact sub_self _
      rcases (hse.exact _).1 hdiff with ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨u, ?_⟩
      change deltaA z - x.1 = frobSubId A u
      apply hse.inj
      rw [map_sub, hdeltaA z, hy, frobSubId_hom, hu, frobSubId_sub]
    · rintro ⟨z, hz⟩
      rw [← hz]
      apply Quotient.sound
      refine ⟨liftB z, ?_⟩
      change ι.toAddHom (deltaA z) - 0 = frobSubId B (liftB z)
      rw [sub_zero, hdeltaA z]
  · -- Exactness at H^1_cont(B)
    intro b
    induction b using Quotient.ind with | _ y =>
    constructor
    · intro hπ0
      rcases Quotient.exact hπ0 with ⟨w, hw⟩
      change π.toAddHom y.1 - 0 = frobSubId C w at hw
      rw [sub_zero] at hw
      rcases hse.surj w with ⟨u, hu⟩
      have hker : π.toAddHom (y.1 - frobSubId B u) = 0 := by
        rw [map_sub, frobSubId_hom, hu, hw, sub_self]
      rcases (hse.exact _).1 hker with ⟨a, ha⟩
      rcases y.2 with ⟨N, hN, hNy, hNnorm⟩
      rcases B.discrete u with ⟨K, hK, hKu⟩
      let M := N * K
      have hM : 0 < M := Nat.mul_pos hN hK
      have hMy : (B.frob^[M]) y.1 = y.1 := frob_iter_mul_fix B K hNy
      have hMu : (B.frob^[M]) u = u := by
        change (B.frob^[N * K]) u = u
        rw [Nat.mul_comm]
        exact frob_iter_mul_fix B N hKu
      have hMa : (A.frob^[M]) a = a := by
        apply hse.inj
        rw [frob_iter_hom, ha, frob_iter_sub, frob_iter_frobSubId, hMy, hMu]
      have hMnorm : frobNorm A M a = 0 := by
        apply hse.inj
        rw [frobNorm_hom, ha, frobNorm_sub, frobNorm_mul_of_fix B K hNy, hNnorm, nsmul_zero,
          frobNorm_frobSubId, hMu, sub_self, sub_zero, map_zero]
      refine ⟨Quotient.mk (contH1Setoid A) ⟨a, ⟨M, hM, hMa, hMnorm⟩⟩, ?_⟩
      apply Quotient.sound
      refine ⟨-u, ?_⟩
      change ι.toAddHom a - y.1 = frobSubId B (-u)
      rw [ha, sub_sub_cancel_left]
      unfold frobSubId
      rw [map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, neg_sub]
    · rintro ⟨a, ha⟩
      rw [← ha]
      induction a using Quotient.ind with | _ x =>
      apply Quotient.sound
      refine ⟨0, ?_⟩
      change π.toAddHom (ι.toAddHom x.1) - 0 = frobSubId C 0
      unfold frobSubId
      rw [(hse.exact _).2 ⟨x.1, rfl⟩, sub_zero, map_zero, sub_zero]
  · -- Surjectivity of H^1_cont(π) when A_{frob} is torsion
    intro hAtors c
    induction c using Quotient.ind with | _ z =>
    rcases (contH1ToCoinvarTors C (Quotient.mk (contH1Setoid C) z)).2 with ⟨n, hn, hnz⟩
    have hmk : qmk C (n • z.1) = qmk C 0 := by
      rw [coinvar_mk_nsmul]; exact hnz
    rcases Quotient.exact hmk with ⟨w, hw⟩
    rw [sub_zero] at hw
    rcases hse.surj z.1 with ⟨y, hy⟩
    rcases hse.surj w with ⟨u, hu⟩
    have hker : π.toAddHom (n • y - frobSubId B u) = 0 := by
      rw [map_sub, map_nsmul, hy, frobSubId_hom, hu, hw, sub_self]
    rcases (hse.exact _).1 hker with ⟨a, ha⟩
    rcases hAtors (Quotient.mk (coinvarSetoid A) a) with ⟨m, hm, hma⟩
    have hmka : qmk A (m • a) = qmk A 0 := by
      rw [coinvar_mk_nsmul]; exact hma
    rcases Quotient.exact hmka with ⟨v, hv⟩
    rw [sub_zero] at hv
    have hmn_tors : (m * n) • qmk B y = 0 := by
      change (m * n) • qmk B y = qmk B 0
      rw [← coinvar_mk_nsmul]
      apply Quotient.sound
      refine ⟨m • u + ι.toAddHom v, ?_⟩
      rw [sub_zero, frobSubId_add, frobSubId_nsmul, ← frobSubId_hom, ← hv, map_nsmul, ha,
        smul_sub, add_sub_cancel, Nat.mul_comm, mul_nsmul]
    rcases contZ1_of_tors B y (m * n) (Nat.mul_pos hm hn) hmn_tors with ⟨N, hN, hNy, hNnorm⟩
    refine ⟨Quotient.mk (contH1Setoid B) ⟨y, ⟨N, hN, hNy, hNnorm⟩⟩, ?_⟩
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change π.toAddHom y - z.1 = frobSubId C 0
    unfold frobSubId
    rw [hy, sub_self, map_zero, sub_zero]

/-! ### 4. Part 3: Adelic Restricted-Product Decomposition under Lang's Surjectivity -/

private lemma frob_iter_sub_mul (M : FrobMod) {n : ℕ} (k : ℕ) {z w : M.carrier}
    (hw : (M.frob^[n]) z - z = w) (hfix : M.frob w = w) :
    (M.frob^[n * k]) z - z = k • w := by
  have hwn : (M.frob^[n]) w = w := by
    have h1 : (M.frob^[1]) w = w := hfix
    simpa [Nat.one_mul] using frob_iter_mul_fix M n h1
  induction k with
  | zero => rw [Nat.mul_zero, zero_nsmul]; exact sub_self z
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    have hstep : (M.frob^[n * k]) ((M.frob^[n]) z) - (M.frob^[n * k]) z = w := by
      rw [← frob_iter_sub, hw]
      exact frob_iter_mul_fix M k hwn
    calc (M.frob^[n * k]) ((M.frob^[n]) z) - z
        = ((M.frob^[n * k]) ((M.frob^[n]) z) - (M.frob^[n * k]) z) +
            ((M.frob^[n * k]) z - z) := (sub_add_sub_cancel _ _ _).symm
      _ = w + k • w := by rw [hstep, ih]
      _ = (k + 1) • w := by rw [succ_nsmul, add_comm]

private lemma list_period_prod {I : Type*} (M : I → FrobMod) (z : ∀ v : I, (M v).carrier) :
    ∀ S : List I, ∃ P : ℕ, 0 < P ∧ ∀ v ∈ S, ((M v).frob^[P]) (z v) = z v := by
  intro S
  induction S with
  | nil => exact ⟨1, Nat.one_pos, fun _ h => nomatch h⟩
  | cons v₀ tl ih =>
    rcases ih with ⟨P, hP, htl⟩
    rcases (M v₀).discrete (z v₀) with ⟨n₀, hn₀, hfv₀⟩
    refine ⟨n₀ * P, Nat.mul_pos hn₀ hP, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hmem
    · exact frob_iter_mul_fix (M v) P hfv₀
    · rw [Nat.mul_comm]
      exact frob_iter_mul_fix (M v) n₀ (htl v hmem)

private lemma frob_iter_mem {M : FrobMod} (U : IntegralSub M) (k : ℕ) {x : M.carrier}
    (hx : U.mem x) : U.mem ((M.frob^[k]) x) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact U.frob_mem ih

private lemma part3_adelic_decomp (I : Type*) (M : I → FrobMod) (U : ∀ v : I, IntegralSub (M v))
    (hLang : ∀ v : I, HasLangSurj (U v))
    (hExp : ∃ E : ℕ, 0 < E ∧ ∀ v : I, ∀ w : (M v).carrier,
      (U v).mem w → (M v).frob w = w → E • w = 0) :
    Function.Bijective (restrictedCoinvarProj M U hLang) ∧
    (∀ (A C : FrobMod) (ι : FrobHom A (RestrictedProd M U))
      (π : FrobHom (RestrictedProd M U) C),
      ShortExactFrob ι π →
      IsTorsionCoinvar A →
      (∀ v : I, ∀ c : ContH1 (M v), c = contH1Zero (M v)) →
      ∀ c : ContH1 C, c = contH1Zero C) := by
  classical
  have hbij : Function.Bijective (restrictedCoinvarProj M U hLang) := by
    constructor
    · -- Injectivity
      intro a b hab
      induction a using Quotient.ind with | _ x =>
      induction b using Quotient.ind with | _ y =>
      rcases hExp with ⟨E, hE, hEexp⟩
      let d : RestrictedProdCarrier M U := x - y
      rcases d.2.1 with ⟨S, hS⟩
      rcases d.2.2 with ⟨n, hn, hdn⟩
      have hcoord : ∀ v : I, ∃ z : (M v).carrier,
          (v ∉ S → (U v).mem z) ∧ frobSubId (M v) z = d.1 v := by
        intro v
        by_cases hv : v ∈ S
        · have hqv : (Quotient.mk (coinvarSetoid (M v)) (x.1 v) : Coinvar (M v)) =
              Quotient.mk (coinvarSetoid (M v)) (y.1 v) :=
            congrFun (congrArg Subtype.val hab) v
          rcases Quotient.exact hqv with ⟨z, hz⟩
          refine ⟨z, fun hnot => absurd hv hnot, ?_⟩
          have hd_eq : d.1 v = x.1 v - y.1 v := by
            change (x + -y).1 v = x.1 v - y.1 v
            rw [sub_eq_add_neg]; rfl
          rw [hd_eq, hz]
        · rcases hLang v (d.1 v) (hS v hv) with ⟨z, hzU, hz⟩
          exact ⟨z, fun _ => hzU, hz⟩
      let z : ∀ v : I, (M v).carrier := fun v => Classical.choose (hcoord v)
      have hzU : ∀ v : I, v ∉ S → (U v).mem (z v) :=
        fun v hv => (Classical.choose_spec (hcoord v)).1 hv
      have hzd : ∀ v : I, frobSubId (M v) (z v) = d.1 v :=
        fun v => (Classical.choose_spec (hcoord v)).2
      rcases list_period_prod M z S with ⟨P, hP, hPS⟩
      let N := (n * E) * P
      have hN : 0 < N := Nat.mul_pos (Nat.mul_pos hn hE) hP
      have hzN : ∀ v : I, ((M v).frob^[N]) (z v) = z v := by
        intro v
        by_cases hv : v ∈ S
        · change ((M v).frob^[n * E * P]) (z v) = z v
          rw [Nat.mul_comm (n * E) P]
          exact frob_iter_mul_fix (M v) (n * E) (hPS v hv)
        · have hwU : (U v).mem (((M v).frob^[n]) (z v) - z v) := by
            rw [sub_eq_add_neg]
            exact (U v).add_mem (frob_iter_mem (U v) n (hzU v hv)) ((U v).neg_mem (hzU v hv))
          have hwfix : (M v).frob (((M v).frob^[n]) (z v) - z v) =
              ((M v).frob^[n]) (z v) - z v := by
            have h0 : frobSubId (M v) (((M v).frob^[n]) (z v) - z v) = 0 := by
              rw [frobSubId_sub, ← frob_iter_frobSubId, hzd v, hdn v, sub_self]
            unfold frobSubId at h0
            exact sub_eq_zero.1 h0
          have hNE : ((M v).frob^[n * E]) (z v) = z v := by
            have hmul := frob_iter_sub_mul (M v) E rfl hwfix
            rw [hEexp v _ hwU hwfix] at hmul
            exact sub_eq_zero.1 hmul
          exact frob_iter_mul_fix (M v) P hNE
      let zRp : (RestrictedProd M U).carrier := ⟨z, ⟨S, hzU⟩, ⟨N, hN, hzN⟩⟩
      apply Quotient.sound
      refine ⟨zRp, ?_⟩
      apply Subtype.ext
      funext v
      have h1 : (x - y).1 v = d.1 v := rfl
      have h2 : (frobSubId (RestrictedProd M U) zRp).1 v = frobSubId (M v) (z v) := by
        unfold frobSubId
        have hsub : (RestrictedProd M U).frob zRp - zRp = (RestrictedProd M U).frob zRp + -zRp :=
          sub_eq_add_neg _ _
        rw [hsub, sub_eq_add_neg]
        rfl
      rw [h1, h2, hzd v]
    · -- Surjectivity
      rintro ⟨f, ⟨S, hS⟩⟩
      have hrep : ∀ v : I, ∃ x : (M v).carrier,
          (v ∉ S → x = 0) ∧ (Quotient.mk (coinvarSetoid (M v)) x : Coinvar (M v)) = f v := by
        intro v
        by_cases hv : v ∈ S
        · rcases Quotient.exists_rep (f v) with ⟨x, hx⟩
          exact ⟨x, fun hnot => absurd hv hnot, hx⟩
        · exact ⟨0, fun _ => rfl, (hS v hv).symm⟩
      let x : ∀ v : I, (M v).carrier := fun v => Classical.choose (hrep v)
      have hx0 : ∀ v : I, v ∉ S → x v = 0 := fun v hv => (Classical.choose_spec (hrep v)).1 hv
      have hxf : ∀ v : I, (Quotient.mk (coinvarSetoid (M v)) (x v) : Coinvar (M v)) = f v :=
        fun v => (Classical.choose_spec (hrep v)).2
      rcases list_period_prod M x S with ⟨P, hP, hPS⟩
      have hxU : ∀ v : I, v ∉ S → (U v).mem (x v) := fun v hv => by
        rw [hx0 v hv]; exact (U v).zero_mem
      have hxP : ∀ v : I, ((M v).frob^[P]) (x v) = x v := by
        intro v
        by_cases hv : v ∈ S
        · exact hPS v hv
        · rw [hx0 v hv, frob_iter_zero]
      refine ⟨Quotient.mk (coinvarSetoid (RestrictedProd M U)) ⟨x, ⟨S, hxU⟩, ⟨P, hP, hxP⟩⟩, ?_⟩
      apply Subtype.ext
      funext v
      exact hxf v
  refine ⟨hbij, ?_⟩
  · -- Vanishing of H^1_cont(C) when all local H^1_cont(M v) vanish and A_{frob} is torsion
    intro A C ι π hse hAtors hloc c
    rcases part2_six_term_exact A (RestrictedProd M U) C ι π hse with
      ⟨_, _, _, _, _, _, hsurj⟩
    rcases hsurj hAtors c with ⟨b, rfl⟩
    have hb0 : b = contH1Zero (RestrictedProd M U) := by
      apply (part1_contH1_bij (RestrictedProd M U)).1
      apply Subtype.ext
      apply hbij.1
      induction b using Quotient.ind with | _ x =>
      rcases (contH1ToCoinvarTors (RestrictedProd M U)
        (Quotient.mk (contH1Setoid (RestrictedProd M U)) x)).2 with ⟨n, hn, hnx⟩
      apply Subtype.ext
      funext v
      change (Quotient.mk (coinvarSetoid (M v)) (x.1.1 v) : Coinvar (M v)) =
        (Quotient.mk (coinvarSetoid (M v)) 0 : Coinvar (M v))
      have hnv : n • qmk (M v) (x.1.1 v) = 0 := by
        have hmk : qmk (RestrictedProd M U) (n • x.1) = qmk (RestrictedProd M U) 0 := by
          rw [coinvar_mk_nsmul]; exact hnx
        rcases Quotient.exact hmk with ⟨z, hz⟩
        rw [sub_zero] at hz
        change n • qmk (M v) (x.1.1 v) = qmk (M v) 0
        rw [← coinvar_mk_nsmul]
        apply Quotient.sound
        refine ⟨z.1 v, ?_⟩
        rw [sub_zero]
        have hns : ∀ k : ℕ, (k • x.1).1 v = k • (x.1.1 v) := by
          intro k
          induction k with
          | zero => rw [zero_nsmul, zero_nsmul]; rfl
          | succ k ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + x.1.1 v) ih
        have h2 : (frobSubId (RestrictedProd M U) z).1 v = frobSubId (M v) (z.1 v) := by
          unfold frobSubId
          have hsub : (RestrictedProd M U).frob z - z = (RestrictedProd M U).frob z + -z :=
            sub_eq_add_neg _ _
          rw [hsub, sub_eq_add_neg]
          rfl
        rw [← hns n, ← h2]
        exact congrFun (congrArg Subtype.val hz) v
      rcases contZ1_of_tors (M v) (x.1.1 v) n hn hnv with ⟨N, hN, hfx, hnorm⟩
      have hloc_eq := hloc v (Quotient.mk (contH1Setoid (M v)) ⟨x.1.1 v, ⟨N, hN, hfx, hnorm⟩⟩)
      rcases Quotient.exact hloc_eq with ⟨z, hz⟩
      exact Quotient.sound ⟨z, hz⟩
    rw [hb0]
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change π.toAddHom 0 - 0 = frobSubId C 0
    unfold frobSubId
    rw [map_zero, sub_self, map_zero, sub_self]

/-! ### 5. Part 4: Disconnected Constant Group Scheme Non-Vanishing Witness -/

private lemma part4_disconnected_witness (m : ℕ) (hm : 2 ≤ m) :
    ShortExactFrob (diagZModHom m) (diffZModHom m) ∧
    ∃ c : ContH1 (constZModFrob m), c ≠ contH1Zero (constZModFrob m) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      exact congrArg Prod.fst hxy
    · intro p
      constructor
      · intro hp
        change p.2 - p.1 = 0 at hp
        have heq : p.2 = p.1 := sub_eq_zero.1 hp
        refine ⟨p.1, ?_⟩
        exact Prod.ext rfl heq.symm
      · rintro ⟨x, rfl⟩
        exact sub_self x
    · intro z
      refine ⟨(0, z), ?_⟩
      change z - 0 = z
      exact sub_zero z
  · let oneM : (constZModFrob m).carrier := (1 : ZMod m)
    have hid : ∀ k : ℕ, ((constZModFrob m).frob^[k]) oneM = oneM := by
      intro k
      induction k with
      | zero => rfl
      | succ j ihj => rw [Function.iterate_succ_apply', ihj]; rfl
    have hnorm_const : ∀ k : ℕ, frobNorm (constZModFrob m) k oneM = ((k : ℕ) : ZMod m) := by
      intro k
      induction k with
      | zero => exact (Nat.cast_zero : ((0 : ℕ) : ZMod m) = 0).symm
      | succ k ih =>
        change (frobNorm (constZModFrob m) k oneM : ZMod m) +
          (((constZModFrob m).frob^[k]) oneM : ZMod m) = ((k + 1 : ℕ) : ZMod m)
        rw [ih, hid k, Nat.cast_add, Nat.cast_one]
        rfl
    have hZ1 : ∃ N : ℕ, 0 < N ∧ ((constZModFrob m).frob^[N]) oneM = oneM ∧
        frobNorm (constZModFrob m) N oneM = 0 := by
      refine ⟨m, by omega, hid m, ?_⟩
      exact (hnorm_const m).trans (ZMod.natCast_self m)
    refine ⟨Quotient.mk (contH1Setoid (constZModFrob m)) ⟨oneM, hZ1⟩, ?_⟩
    intro heq
    rcases Quotient.exact heq with ⟨z, hz⟩
    change (1 : ZMod m) - (0 : ZMod m) = (z : ZMod m) - (z : ZMod m) at hz
    rw [sub_zero, sub_self] at hz
    have : Fact (1 < m) := ⟨by omega⟩
    exact (one_ne_zero : (1 : ZMod m) ≠ 0) hz

private theorem main_proved : type_of% @OMA.S_mo_120434.main :=
  ⟨part1_contH1_bij, part2_six_term_exact, part3_adelic_decomp, part4_disconnected_witness⟩

end OMA.P_mo_120434

theorem OMA.solution : type_of% @OMA.S_mo_120434.main := OMA.P_mo_120434.main_proved
