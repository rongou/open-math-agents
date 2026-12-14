import OMAStatements.S_mo_135799

open OMA.S_mo_135799

namespace OMA.P_mo_135799

/-! ## Basic Ring and Module Lemmas -/

lemma ring_add_zero (R : CommRingData) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma ring_add_right_neg (R : CommRingData) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

lemma ring_mul_one (R : CommRingData) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma ring_right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

lemma ring_add_left_cancel (R : CommRingData) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

lemma ring_zero_mul (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← ring_right_distrib, R.zero_add, ring_add_zero]
  exact ring_add_left_cancel R h

lemma ring_mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, ring_zero_mul]

lemma ring_neg_mul (R : CommRingData) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul (R.neg a) b) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← ring_right_distrib, ring_add_right_neg, ring_zero_mul, ring_add_right_neg]
  exact ring_add_left_cancel R h

lemma ring_mul_neg (R : CommRingData) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

lemma mod_add_zero {R : CommRingData} (M : ModData R) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma mod_add_right_neg {R : CommRingData} (M : ModData R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

lemma mod_add_left_cancel {R : CommRingData} (M : ModData R) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

lemma mod_neg_zero {R : CommRingData} (M : ModData R) : M.neg M.zero = M.zero := by
  have h : M.add M.zero (M.neg M.zero) = M.add M.zero M.zero := by
    rw [mod_add_right_neg, M.zero_add]
  exact mod_add_left_cancel M h

lemma mod_zero_smul {R : CommRingData} (M : ModData R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, mod_add_zero]
  exact mod_add_left_cancel M h

lemma mod_smul_zero {R : CommRingData} (M : ModData R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, mod_add_zero]
  exact mod_add_left_cancel M h

lemma mod_neg_smul {R : CommRingData} (M : ModData R) (r : R.carrier) (x : M.carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  have h : M.add (M.smul r x) (M.smul (R.neg r) x) = M.add (M.smul r x) (M.neg (M.smul r x)) := by
    rw [← M.add_smul, ring_add_right_neg, mod_zero_smul, mod_add_right_neg]
  exact mod_add_left_cancel M h

lemma mod_smul_neg {R : CommRingData} (M : ModData R) (r : R.carrier) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  have h : M.add (M.smul r x) (M.smul r (M.neg x)) = M.add (M.smul r x) (M.neg (M.smul r x)) := by
    rw [← M.smul_add, mod_add_right_neg, mod_smul_zero, mod_add_right_neg]
  exact mod_add_left_cancel M h

lemma mod_sub_eq_add {R : CommRingData} (M : ModData R) (x y z : M.carrier)
    (h : M.add x (M.neg y) = z) : M.add y z = x := by
  rw [← h, M.add_comm y, M.add_assoc, M.add_left_neg, mod_add_zero]

lemma hom_map_zero {R : CommRingData} {M N : ModData R} (f : ModHomData M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero]
  exact mod_add_left_cancel N h

lemma hom_map_neg {R : CommRingData} {M N : ModData R} (f : ModHomData M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun x) (f.toFun (M.neg x)) = N.add (f.toFun x) (N.neg (f.toFun x)) := by
    rw [← f.map_add, mod_add_right_neg, hom_map_zero, mod_add_right_neg]
  exact mod_add_left_cancel N h

/-! ## Finite Sums in Modules and Rings -/

lemma finSumMod_add {R : CommRingData} (M : ModData R) :
    ∀ {n : Nat} (f g : Fin n → M.carrier),
      finSumMod M (fun i => M.add (f i) (g i)) = M.add (finSumMod M f) (finSumMod M g)
  | 0, _, _ => by simp [finSumMod, M.zero_add]
  | n + 1, f, g => by
    simp only [finSumMod]
    rw [finSumMod_add M (fun i => f i.succ) (fun i => g i.succ)]
    rw [M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc, M.add_comm (g ⟨0, Nat.zero_lt_succ n⟩), M.add_assoc]

lemma finSumMod_smul {R : CommRingData} (M : ModData R) (r : R.carrier) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      finSumMod M (fun i => M.smul r (f i)) = M.smul r (finSumMod M f)
  | 0, _ => by simp [finSumMod, mod_smul_zero]
  | n + 1, f => by
    simp only [finSumMod]
    rw [finSumMod_smul M r (fun i => f i.succ), M.smul_add]

lemma finSumMod_mem_submod {R : CommRingData} {M : ModData R} (P : SubmodData M) :
    ∀ {n : Nat} (f : Fin n → M.carrier), (∀ i, P.mem (f i)) → P.mem (finSumMod M f)
  | 0, _, _ => P.zero_mem
  | _ + 1, f, hf =>
    P.add_mem (hf ⟨0, Nat.zero_lt_succ _⟩) (finSumMod_mem_submod P (fun i => f i.succ) (fun i => hf i.succ))

lemma finSumMod_one {R : CommRingData} (M : ModData R) (f : Fin 1 → M.carrier) :
    finSumMod M f = f ⟨0, Nat.zero_lt_one⟩ := by
  simp only [finSumMod]
  exact mod_add_zero M _

lemma finSumRing_one (R : CommRingData) (f : Fin 1 → R.carrier) :
    finSumRing R f = f ⟨0, Nat.zero_lt_one⟩ := by
  simp only [finSumRing]
  exact ring_add_zero R _

/-! ## Part 1 and Part 2: Noetherian Pseudo-Coherence and Perfectness -/

def kerSubmod {P : CommRingData} {M : ModData P} {n : Nat}
    (ε : ModHomData (freeMod P n) M) : SubmodData (freeMod P n) where
  mem v := ε.toFun v = M.zero
  zero_mem := hom_map_zero ε
  add_mem {x y} hx hy := by rw [ε.map_add, hx, hy, M.zero_add]
  smul_mem r {x} hx := by rw [ε.map_smul, hx, mod_smul_zero]

def kerMod {P : CommRingData} {M : ModData P} {n : Nat}
    (ε : ModHomData (freeMod P n) M) : ModData P where
  carrier := { v : (freeMod P n).carrier // ε.toFun v = M.zero }
  zero := ⟨(freeMod P n).zero, hom_map_zero ε⟩
  add x y := ⟨(freeMod P n).add x.1 y.1, by rw [ε.map_add, x.2, y.2, M.zero_add]⟩
  neg x := ⟨(freeMod P n).neg x.1, by rw [hom_map_neg, x.2, mod_neg_zero]⟩
  smul r x := ⟨(freeMod P n).smul r x.1, by rw [ε.map_smul, x.2, mod_smul_zero]⟩
  add_assoc x y z := Subtype.ext ((freeMod P n).add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext ((freeMod P n).add_comm x.1 y.1)
  zero_add x := Subtype.ext ((freeMod P n).zero_add x.1)
  add_left_neg x := Subtype.ext ((freeMod P n).add_left_neg x.1)
  one_smul x := Subtype.ext ((freeMod P n).one_smul x.1)
  mul_smul r s x := Subtype.ext ((freeMod P n).mul_smul r s x.1)
  smul_add r x y := Subtype.ext ((freeMod P n).smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext ((freeMod P n).add_smul r s x.1)

def kerIncl {P : CommRingData} {M : ModData P} {n : Nat}
    (ε : ModHomData (freeMod P n) M) : ModHomData (kerMod ε) (freeMod P n) where
  toFun := Subtype.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

lemma fg_hasFreeRes (P : CommRingData) (hNoeth : IsNoetherianRing P) :
    ∀ (m : Nat) (M : ModData P), IsFinitelyGeneratedMod M → HasFreeResOfLength m M
  | 0, M, ⟨n, ε, hsurj⟩ => HasFreeResOfLength.zero n ε hsurj
  | m + 1, M, ⟨n, ε, hsurj⟩ => by
    obtain ⟨n', d, hd⟩ := hNoeth n (kerSubmod ε)
    have hex : IsExactAt d ε :=
      ⟨fun u => (hd (d.toFun u)).mpr ⟨u, rfl⟩, fun v hv => (hd v).mp hv⟩
    have hK : ∀ v, ε.toFun v = M.zero ↔ ∃ k, (kerIncl ε).toFun k = v :=
      fun v => ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
    have hK_inj : ∀ k₁ k₂, (kerIncl ε).toFun k₁ = (kerIncl ε).toFun k₂ → k₁ = k₂ :=
      fun _ _ h => Subtype.ext h
    let πK : ModHomData (freeMod P n') (kerMod ε) :=
      { toFun := fun u => ⟨d.toFun u, (hd (d.toFun u)).mpr ⟨u, rfl⟩⟩
        map_add := fun x y => Subtype.ext (d.map_add x y)
        map_smul := fun r x => Subtype.ext (d.map_smul r x) }
    have hfgK : IsFinitelyGeneratedMod (kerMod ε) :=
      ⟨n', πK, fun ⟨v, hv⟩ => by
        obtain ⟨u, hu⟩ := (hd v).mp hv
        exact ⟨u, Subtype.ext hu⟩⟩
    exact HasFreeResOfLength.succ n ε hsurj n' d hex (kerMod ε) (kerIncl ε) hK hK_inj
      (fg_hasFreeRes P hNoeth m (kerMod ε) hfgK)

lemma part1a (P : CommRingData) (M : ModData P)
    (hNoeth : IsNoetherianRing P) (hfg : IsFinitelyGeneratedMod M) :
    IsPseudoCoherentMod M :=
  fun m => fg_hasFreeRes P hNoeth m M hfg

lemma restrictMod_fg {P B : CommRingData} (π : RingHomData P B)
    (hsurj : ∀ b, ∃ p, π.toFun p = b) : IsFinitelyGeneratedMod (restrictMod π) := by
  let ε : ModHomData (freeMod P 1) (restrictMod π) :=
    { toFun := fun v => π.toFun (v ⟨0, Nat.zero_lt_one⟩)
      map_add := fun x y => π.map_add _ _
      map_smul := fun r x => π.map_mul _ _ }
  refine ⟨1, ε, fun b => ?_⟩
  obtain ⟨p, hp⟩ := hsurj b
  exact ⟨fun _ => p, hp⟩

lemma part1b (A B : CommRingData) (φ : RingHomData A B)
    (hpres : HasFiniteTypeNoetherianPres φ) : IsPseudoCoherentMap φ := by
  obtain ⟨P, ι, π, hcomp, hNoeth, hft, hsurj⟩ := hpres
  exact ⟨P, ι, π, hcomp, hft, hsurj, part1a P (restrictMod π) hNoeth (restrictMod_fg π hsurj)⟩

lemma part2a (A B : CommRingData) (φ : RingHomData A B) :
    IsPerfectMap φ → HasFiniteTorDim φ :=
  fun h => h.2

lemma part2b (A B : CommRingData) (φ : RingHomData A B)
    (hpres : HasFiniteTypeNoetherianPres φ) :
    HasFiniteTorDim φ ↔ IsPerfectMap φ :=
  ⟨fun htor => ⟨part1b A B φ hpres, htor⟩, fun hperf => hperf.2⟩

/-! ## Part 3a & 3b: `intRing` and `ratRing` are Noetherian -/

def linComb (R : CommRingData) {m n : Nat} (gen : Fin m → (freeMod R n).carrier)
    (u : Fin m → R.carrier) : (freeMod R n).carrier :=
  finSumMod (freeMod R n) (fun j => (freeMod R n).smul (u j) (gen j))

def linCombHom (R : CommRingData) {m n : Nat} (gen : Fin m → (freeMod R n).carrier) :
    ModHomData (freeMod R m) (freeMod R n) where
  toFun := linComb R gen
  map_add x y := by
    simp only [linComb]
    have h : (fun j => (freeMod R n).smul (((freeMod R m).add x y) j) (gen j)) =
             (fun j => (freeMod R n).add ((freeMod R n).smul (x j) (gen j))
                                         ((freeMod R n).smul (y j) (gen j))) := by
      funext j
      exact (freeMod R n).add_smul (x j) (y j) (gen j)
    rw [h, finSumMod_add]
  map_smul r x := by
    simp only [linComb]
    have h : (fun j => (freeMod R n).smul (((freeMod R m).smul r x) j) (gen j)) =
             (fun j => (freeMod R n).smul r ((freeMod R n).smul (x j) (gen j))) := by
      funext j
      exact (freeMod R n).mul_smul r (x j) (gen j)
    rw [h, finSumMod_smul]

lemma linComb_mem {R : CommRingData} {n : Nat} (P : SubmodData (freeMod R n))
    {m : Nat} (gen : Fin m → (freeMod R n).carrier) (hgen : ∀ j, P.mem (gen j))
    (u : Fin m → R.carrier) : P.mem (linComb R gen u) :=
  finSumMod_mem_submod P _ (fun j => P.smul_mem (u j) (hgen j))

def finCons {α : Type _} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a f

def finTail {α : Type _} {n : Nat} (f : Fin (n + 1) → α) : Fin n → α :=
  fun i => f i.succ

lemma linComb_cons (R : CommRingData) {m n : Nat}
    (v₀ : (freeMod R (n + 1)).carrier) (gen : Fin m → (freeMod R (n + 1)).carrier)
    (q : R.carrier) (u : Fin m → R.carrier) :
    linComb R (finCons v₀ gen) (finCons q u) =
      (freeMod R (n + 1)).add ((freeMod R (n + 1)).smul q v₀) (linComb R gen u) := by
  simp only [linComb, finSumMod, finCons]
  have hz : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
  rw [hz, Fin.cases_zero, Fin.cases_zero]
  simp only [Fin.cases_succ]

lemma fin_cons_zero_eq_zero (R : CommRingData) (n : Nat) :
    finCons R.zero (freeMod R n).zero = (freeMod R (n + 1)).zero := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

lemma fin_cons_zero_add (R : CommRingData) {n : Nat} (x y : (freeMod R n).carrier) :
    finCons R.zero ((freeMod R n).add x y) =
      (freeMod R (n + 1)).add (finCons R.zero x) (finCons R.zero y) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change R.zero = R.add R.zero R.zero
  rw [R.zero_add]

lemma fin_cons_zero_smul (R : CommRingData) {n : Nat} (r : R.carrier)
    (x : (freeMod R n).carrier) :
    finCons R.zero ((freeMod R n).smul r x) =
      (freeMod R (n + 1)).smul r (finCons R.zero x) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change R.zero = R.mul r R.zero
  rw [ring_mul_zero]

lemma fin_cons_zero_linComb (R : CommRingData) {m n : Nat}
    (gen : Fin m → (freeMod R n).carrier) (u : Fin m → R.carrier) :
    linComb R (fun j => finCons R.zero (gen j)) u = finCons R.zero (linComb R gen u) := by
  induction m with
  | zero =>
    simp only [linComb, finSumMod]
    exact (fin_cons_zero_eq_zero R n).symm
  | succ m ih =>
    simp only [linComb, finSumMod]
    change (freeMod R (n + 1)).add
        ((freeMod R (n + 1)).smul (u ⟨0, Nat.zero_lt_succ m⟩) (finCons R.zero (gen ⟨0, Nat.zero_lt_succ m⟩)))
        (linComb R (fun j => finCons R.zero (gen j.succ)) (fun j => u j.succ)) =
      finCons R.zero ((freeMod R n).add
        ((freeMod R n).smul (u ⟨0, Nat.zero_lt_succ m⟩) (gen ⟨0, Nat.zero_lt_succ m⟩))
        (linComb R (fun j => gen j.succ) (fun j => u j.succ)))
    rw [ih (fun j => gen j.succ) (fun j => u j.succ)]
    rw [← fin_cons_zero_smul, ← fin_cons_zero_add]

def tailSubmod (R : CommRingData) {n : Nat} (P : SubmodData (freeMod R (n + 1))) :
    SubmodData (freeMod R n) where
  mem w := P.mem (finCons R.zero w)
  zero_mem := by
    change P.mem (finCons R.zero (freeMod R n).zero)
    rw [fin_cons_zero_eq_zero]; exact P.zero_mem
  add_mem {x y} hx hy := by
    change P.mem (finCons R.zero ((freeMod R n).add x y))
    rw [fin_cons_zero_add]; exact P.add_mem hx hy
  smul_mem r {x} hx := by
    change P.mem (finCons R.zero ((freeMod R n).smul r x))
    rw [fin_cons_zero_smul]; exact P.smul_mem r hx

lemma fin_eq_cons_zero_tail (R : CommRingData) {n : Nat} (v : (freeMod R (n + 1)).carrier)
    (hv : v 0 = R.zero) : v = finCons R.zero (finTail v) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact hv

lemma submod_step_zero (R : CommRingData) {n : Nat} (P : SubmodData (freeMod R (n + 1)))
    (h0 : ∀ v, P.mem v → v 0 = R.zero)
    {m : Nat} (gen' : Fin m → (freeMod R n).carrier)
    (hgen' : ∀ j, (tailSubmod R P).mem (gen' j))
    (hspan' : ∀ w, (tailSubmod R P).mem w → ∃ u, linComb R gen' u = w) :
    ∃ (m₁ : Nat) (gen : Fin m₁ → (freeMod R (n + 1)).carrier),
      (∀ j, P.mem (gen j)) ∧ (∀ v, P.mem v → ∃ u, linComb R gen u = v) := by
  refine ⟨m, fun j => finCons R.zero (gen' j), hgen', fun v hv => ?_⟩
  have hv0 : v 0 = R.zero := h0 v hv
  have htail : (tailSubmod R P).mem (finTail v) := by
    change P.mem (finCons R.zero (finTail v))
    rw [← fin_eq_cons_zero_tail R v hv0]
    exact hv
  obtain ⟨u, hu⟩ := hspan' (finTail v) htail
  refine ⟨u, ?_⟩
  rw [fin_cons_zero_linComb, hu, ← fin_eq_cons_zero_tail R v hv0]

lemma submod_step_pivot (R : CommRingData) {n : Nat} (P : SubmodData (freeMod R (n + 1)))
    (v₀ : (freeMod R (n + 1)).carrier) (hv₀ : P.mem v₀)
    (hdiv : ∀ v, P.mem v → ∃ q : R.carrier,
      ((freeMod R (n + 1)).add v ((freeMod R (n + 1)).neg ((freeMod R (n + 1)).smul q v₀))) 0 = R.zero)
    {m : Nat} (gen' : Fin m → (freeMod R n).carrier)
    (hgen' : ∀ j, (tailSubmod R P).mem (gen' j))
    (hspan' : ∀ w, (tailSubmod R P).mem w → ∃ u, linComb R gen' u = w) :
    ∃ (m₁ : Nat) (gen : Fin m₁ → (freeMod R (n + 1)).carrier),
      (∀ j, P.mem (gen j)) ∧ (∀ v, P.mem v → ∃ u, linComb R gen u = v) := by
  let gen : Fin (m + 1) → (freeMod R (n + 1)).carrier :=
    finCons v₀ (fun j => finCons R.zero (gen' j))
  refine ⟨m + 1, gen, fun j => Fin.cases hv₀ hgen' j, fun v hv => ?_⟩
  obtain ⟨q, hq⟩ := hdiv v hv
  let rem := (freeMod R (n + 1)).add v ((freeMod R (n + 1)).neg ((freeMod R (n + 1)).smul q v₀))
  have hrem_mem : P.mem rem := by
    apply P.add_mem hv
    have hsm : P.mem ((freeMod R (n + 1)).smul q v₀) := P.smul_mem q hv₀
    have hneg : (freeMod R (n + 1)).neg ((freeMod R (n + 1)).smul q v₀) =
        (freeMod R (n + 1)).smul (R.neg R.one) ((freeMod R (n + 1)).smul q v₀) := by
      rw [mod_neg_smul, (freeMod R (n + 1)).one_smul]
    rw [hneg]
    exact P.smul_mem (R.neg R.one) hsm
  have htail : (tailSubmod R P).mem (finTail rem) := by
    change P.mem (finCons R.zero (finTail rem))
    rw [← fin_eq_cons_zero_tail R rem hq]
    exact hrem_mem
  obtain ⟨u', hu'⟩ := hspan' (finTail rem) htail
  refine ⟨finCons q u', ?_⟩
  dsimp only [gen]
  have hcons := linComb_cons R v₀ (fun j => finCons R.zero (gen' j)) q u'
  rw [hcons, fin_cons_zero_linComb, hu', ← fin_eq_cons_zero_tail R rem hq]
  exact mod_sub_eq_add (freeMod R (n + 1)) v _ rem rfl

lemma nat_least_below (S : Nat → Prop) :
    ∀ k, (∃ j, j ≤ k ∧ S j) → ∃ m, S m ∧ ∀ j, j < m → ¬ S j
  | 0, ⟨j, hj, hSj⟩ =>
    ⟨0, Nat.le_zero.mp hj ▸ hSj, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, ⟨j, hj, hSj⟩ => by
    by_cases hprev : ∃ i, i ≤ k ∧ S i
    · exact nat_least_below S k hprev
    · have hjk : j = k + 1 := by
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact absurd ⟨j, Nat.lt_succ_iff.mp hlt, hSj⟩ hprev
        · exact heq
      exact ⟨k + 1, hjk ▸ hSj, fun i hik hi => hprev ⟨i, Nat.lt_succ_iff.mp hik, hi⟩⟩

lemma nat_least_witness (S : Nat → Prop) (h : ∃ k, S k) :
    ∃ m, S m ∧ ∀ j, j < m → ¬ S j := by
  obtain ⟨k, hk⟩ := h
  exact nat_least_below S k ⟨k, Nat.le_refl k, hk⟩

lemma int_pos_ofNat (x : Int) (hx : 0 < x) :
    x = ((x.natAbs - 1 + 1 : Nat) : Int) := by
  omega

lemma int_neg_ofNat (x : Int) (hx : ¬ 0 < x) (hx0 : x ≠ 0) :
    -x = (((-x).natAbs - 1 + 1 : Nat) : Int) := by
  omega

lemma int_rem_sub (x d : Int) :
    x + -((x / d) * d) = x % d := by
  have hdiv := Int.ediv_mul_add_emod x d
  omega

lemma int_rem_zero (x d : Int) (hrem : x % d = 0) :
    x + -((x / d) * d) = 0 := by
  rw [int_rem_sub, hrem]

lemma int_rem_nonzero (x : Int) (k₀ : Nat) (hrem : x % ((k₀ + 1 : Nat) : Int) ≠ 0) :
    (x % ((k₀ + 1 : Nat) : Int)).natAbs - 1 < k₀ ∧
    x % ((k₀ + 1 : Nat) : Int) = (((x % ((k₀ + 1 : Nat) : Int)).natAbs - 1 + 1 : Nat) : Int) := by
  have hd_pos : 0 < ((k₀ + 1 : Nat) : Int) := by omega
  have hd_ne : ((k₀ + 1 : Nat) : Int) ≠ 0 := by omega
  have hnonneg : 0 ≤ x % ((k₀ + 1 : Nat) : Int) := Int.emod_nonneg x hd_ne
  have hlt : x % ((k₀ + 1 : Nat) : Int) < ((k₀ + 1 : Nat) : Int) := Int.emod_lt_of_pos x hd_pos
  exact ⟨by omega, by omega⟩

lemma int_submod_finitely_gen :
    ∀ (n : Nat) (P : SubmodData (freeMod intRing n)),
      ∃ (m : Nat) (gen : Fin m → (freeMod intRing n).carrier),
        (∀ j, P.mem (gen j)) ∧ (∀ v, P.mem v → ∃ u, linComb intRing gen u = v)
  | 0, P => ⟨0, Fin.elim0, fun j => j.elim0, fun v _ => ⟨Fin.elim0, funext fun i => i.elim0⟩⟩
  | n + 1, P => by
    obtain ⟨m, gen', hgen', hspan'⟩ := int_submod_finitely_gen n (tailSubmod intRing P)
    by_cases h0 : ∀ v, P.mem v → v 0 = intRing.zero
    · exact submod_step_zero intRing P h0 gen' hgen' hspan'
    · let S (k : Nat) : Prop :=
        ∃ v : (freeMod intRing (n + 1)).carrier, P.mem v ∧ (v 0 : Int) = ((k + 1 : Nat) : Int)
      have hex : ∃ k, S k := by
        have hex0 : ∃ v, P.mem v ∧ v 0 ≠ intRing.zero := by
          apply Classical.byContradiction
          intro hneg
          apply h0
          intro v hv
          apply Classical.byContradiction
          intro hv0
          exact hneg ⟨v, hv, hv0⟩
        obtain ⟨v, hv, hv0⟩ := hex0
        let x : Int := v 0
        have hx0 : x ≠ 0 := hv0
        by_cases hpos : 0 < x
        · exact ⟨x.natAbs - 1, v, hv, int_pos_ofNat x hpos⟩
        · refine ⟨(-x).natAbs - 1, (freeMod intRing (n + 1)).neg v, ?_, ?_⟩
          · have hnegv : (freeMod intRing (n + 1)).neg v =
                (freeMod intRing (n + 1)).smul (intRing.neg intRing.one) v := by
              rw [mod_neg_smul, (freeMod intRing (n + 1)).one_smul]
            rw [hnegv]
            exact P.smul_mem (intRing.neg intRing.one) hv
          · exact int_neg_ofNat x hpos hx0
      obtain ⟨k₀, ⟨v₀, hv₀, hv₀_eq⟩, hk₀_min⟩ := nat_least_witness S hex
      refine submod_step_pivot intRing P v₀ hv₀ (fun v hv => ?_) gen' hgen' hspan'
      let d : Int := ((k₀ + 1 : Nat) : Int)
      let x : Int := v 0
      let q : Int := x / d
      refine ⟨q, ?_⟩
      by_cases hrem0 : x % d = 0
      · have hgoal : ∀ a b : Int, a = x → b = d → a + -(q * b) = 0 := by
          intro a b ha hb
          rw [ha, hb]
          exact int_rem_zero x d hrem0
        exact hgoal (v 0) (v₀ 0) rfl hv₀_eq
      · exfalso
        let rem := (freeMod intRing (n + 1)).add v
          ((freeMod intRing (n + 1)).neg ((freeMod intRing (n + 1)).smul q v₀))
        have hrem_mem : P.mem rem := by
          apply P.add_mem hv
          have hneg : (freeMod intRing (n + 1)).neg ((freeMod intRing (n + 1)).smul q v₀) =
              (freeMod intRing (n + 1)).smul (intRing.neg intRing.one)
                ((freeMod intRing (n + 1)).smul q v₀) := by
            rw [mod_neg_smul, (freeMod intRing (n + 1)).one_smul]
          rw [hneg]
          exact P.smul_mem (intRing.neg intRing.one) (P.smul_mem q hv₀)
        have hrem_0 : (rem 0 : Int) = x % d := by
          have haux : ∀ a b : Int, a = x → b = d → a + -(q * b) = x % d := by
            intro a b ha hb
            rw [ha, hb]
            exact int_rem_sub x d
          exact haux (v 0) (v₀ 0) rfl hv₀_eq
        obtain ⟨hk₁_lt, hk₁_eq⟩ := int_rem_nonzero x k₀ hrem0
        exact hk₀_min ((x % d).natAbs - 1) hk₁_lt ⟨rem, hrem_mem, hrem_0.trans hk₁_eq⟩

lemma intRing_isNoetherian : IsNoetherianRing intRing := by
  intro n P
  obtain ⟨m, gen, hgen, hspan⟩ := int_submod_finitely_gen n P
  refine ⟨m, linCombHom intRing gen, fun v => ⟨hspan v, fun ⟨u, hu⟩ => ?_⟩⟩
  rw [← hu]
  exact linComb_mem P gen hgen u

lemma ratRing_exists_inv (q : ratRing.carrier) (hq : q ≠ ratRing.zero) :
    ∃ qinv : ratRing.carrier, ratRing.mul q qinv = ratRing.one := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  rw [← ha] at hq ⊢
  have hanum : a.num ≠ 0 := by
    intro h0
    apply hq
    apply Quotient.sound
    change a.num * Int.ofNat 1 = 0 * Int.ofNat a.den
    rw [h0]
    simp
  have hden_pos : 0 < a.num.natAbs := Int.natAbs_pos.mpr hanum
  by_cases hpos : 0 < a.num
  · refine ⟨Quotient.mk ratSetoid ⟨Int.ofNat a.den, a.num.natAbs, hden_pos⟩, ?_⟩
    apply Quotient.sound
    change (a.num * Int.ofNat a.den) * Int.ofNat 1 = 1 * Int.ofNat (a.den * a.num.natAbs)
    have hcast : Int.ofNat a.num.natAbs = a.num := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hpos)
    have hmul : Int.ofNat (a.den * a.num.natAbs) = Int.ofNat a.den * Int.ofNat a.num.natAbs := rfl
    rw [hmul, hcast, Int.one_mul]
    change a.num * Int.ofNat a.den * 1 = Int.ofNat a.den * a.num
    rw [Int.mul_one, Int.mul_comm]
  · refine ⟨Quotient.mk ratSetoid ⟨-Int.ofNat a.den, a.num.natAbs, hden_pos⟩, ?_⟩
    apply Quotient.sound
    change (a.num * (-Int.ofNat a.den)) * Int.ofNat 1 = 1 * Int.ofNat (a.den * a.num.natAbs)
    have hneg : Int.ofNat a.num.natAbs = -a.num :=
      Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hpos)
    have hmul : Int.ofNat (a.den * a.num.natAbs) = Int.ofNat a.den * Int.ofNat a.num.natAbs := rfl
    rw [hmul, hneg, Int.one_mul]
    change a.num * (-Int.ofNat a.den) * 1 = Int.ofNat a.den * (-a.num)
    rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]

lemma rat_submod_finitely_gen :
    ∀ (n : Nat) (P : SubmodData (freeMod ratRing n)),
      ∃ (m : Nat) (gen : Fin m → (freeMod ratRing n).carrier),
        (∀ j, P.mem (gen j)) ∧ (∀ v, P.mem v → ∃ u, linComb ratRing gen u = v)
  | 0, P => ⟨0, Fin.elim0, fun j => j.elim0, fun v _ => ⟨Fin.elim0, funext fun i => i.elim0⟩⟩
  | n + 1, P => by
    obtain ⟨m, gen', hgen', hspan'⟩ := rat_submod_finitely_gen n (tailSubmod ratRing P)
    by_cases h0 : ∀ v, P.mem v → v 0 = ratRing.zero
    · exact submod_step_zero ratRing P h0 gen' hgen' hspan'
    · have hex : ∃ v, P.mem v ∧ v 0 ≠ ratRing.zero := by
        apply Classical.byContradiction
        intro hneg
        apply h0
        intro v hv
        apply Classical.byContradiction
        intro hv0
        exact hneg ⟨v, hv, hv0⟩
      obtain ⟨v₀, hv₀, hv₀_ne⟩ := hex
      obtain ⟨qinv, hqinv⟩ := ratRing_exists_inv (v₀ 0) hv₀_ne
      refine submod_step_pivot ratRing P v₀ hv₀ (fun v hv => ?_) gen' hgen' hspan'
      let q : ratRing.carrier := ratRing.mul (v 0) qinv
      refine ⟨q, ?_⟩
      change ratRing.add (v 0) (ratRing.neg (ratRing.mul (ratRing.mul (v 0) qinv) (v₀ 0))) =
        ratRing.zero
      rw [ratRing.mul_assoc, ratRing.mul_comm qinv (v₀ 0), hqinv, ring_mul_one]
      exact ring_add_right_neg ratRing (v 0)

lemma ratRing_isNoetherian : IsNoetherianRing ratRing := by
  intro n P
  obtain ⟨m, gen, hgen, hspan⟩ := rat_submod_finitely_gen n P
  refine ⟨m, linCombHom ratRing gen, fun v => ⟨hspan v, fun ⟨u, hu⟩ => ?_⟩⟩
  rw [← hu]
  exact linComb_mem P gen hgen u

/-! ## Part 3c & 3d: `ℤ → ℚ` is Flat and Has Finite Tor Dimension -/

def prodDen : {k : Nat} → (Fin k → RatPre) → Nat
  | 0, _ => 1
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩).den * prodDen (fun i => f i.succ)

lemma prodDen_pos : ∀ {k : Nat} (f : Fin k → RatPre), 0 < prodDen f
  | 0, _ => Nat.zero_lt_one
  | _ + 1, f => Nat.mul_pos (f ⟨0, Nat.zero_lt_succ _⟩).den_pos (prodDen_pos _)

def cofactor : {k : Nat} → (Fin k → RatPre) → Fin k → Nat
  | 0, _, i => i.elim0
  | _ + 1, f, i =>
    Fin.cases (prodDen (fun j => f j.succ))
      (fun j => (f ⟨0, Nat.zero_lt_succ _⟩).den * cofactor (fun l => f l.succ) j) i

lemma den_mul_cofactor :
    ∀ {k : Nat} (f : Fin k → RatPre) (i : Fin k), (f i).den * cofactor f i = prodDen f
  | 0, _, i => i.elim0
  | _ + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [cofactor, prodDen, Fin.cases_succ]
      rw [← Nat.mul_assoc, Nat.mul_comm (f j.succ).den, Nat.mul_assoc]
      congr 1
      exact den_mul_cofactor (fun l => f l.succ) j

lemma finSumMod_intToRat_mul (y : ratRing.carrier) :
    ∀ {n : Nat} (g : Fin n → intRing.carrier),
      finSumMod (restrictMod intToRat) (fun i => (restrictMod intToRat).smul (g i) y) =
        ratRing.mul (intToRat.toFun (finSumRing intRing g)) y
  | 0, _ => by
    simp only [finSumMod, finSumRing]
    change ratRing.zero = ratRing.mul (intToRat.toFun intRing.zero) y
    rw [intToRat.map_zero, ring_zero_mul]
  | n + 1, g => by
    simp only [finSumMod, finSumRing]
    rw [finSumMod_intToRat_mul y (fun i => g i.succ)]
    change ratRing.add (ratRing.mul (intToRat.toFun (g ⟨0, Nat.zero_lt_succ n⟩)) y)
        (ratRing.mul (intToRat.toFun (finSumRing intRing (fun i => g i.succ))) y) =
      ratRing.mul (intToRat.toFun (intRing.add (g ⟨0, Nat.zero_lt_succ n⟩)
        (finSumRing intRing (fun i => g i.succ)))) y
    rw [intToRat.map_add, ring_right_distrib]

lemma intToRat_isFlat : IsFlatMod (restrictMod intToRat) := by
  intro n r m hsum
  classical
  let rep : Fin n → RatPre := fun i => Classical.choose (Quotient.exists_rep (m i))
  have hrep : ∀ i, Quotient.mk ratSetoid (rep i) = m i :=
    fun i => Classical.choose_spec (Quotient.exists_rep (m i))
  let D : Nat := prodDen rep
  have hD : 0 < D := prodDen_pos rep
  let y₀ : ratRing.carrier := Quotient.mk ratSetoid ⟨1, D, hD⟩
  let c : Fin n → intRing.carrier := fun i => (rep i).num * Int.ofNat (cofactor rep i)
  have hm_eq : ∀ i, m i = ratRing.mul (intToRat.toFun (c i)) y₀ := by
    intro i
    rw [← hrep i]
    apply Quotient.sound
    change (rep i).num * Int.ofNat (1 * D) =
      (((rep i).num * Int.ofNat (cofactor rep i)) * 1) * Int.ofNat (rep i).den
    have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
    have hDc : D = (rep i).den * cofactor rep i := (den_mul_cofactor rep i).symm
    have h1_eq : Int.ofNat 1 = 1 := rfl
    rw [hDc, hmul 1 ((rep i).den * cofactor rep i), hmul (rep i).den (cofactor rep i),
      h1_eq, Int.one_mul, Int.mul_one]
    ac_rfl
  refine ⟨1, fun i _ => c i, fun _ => y₀, fun i => ?_, fun _ => ?_⟩
  · rw [finSumMod_one]
    exact hm_eq i
  · let S : Int := finSumRing intRing (fun i => intRing.mul (r i) (c i))
    have h1 : finSumMod (restrictMod intToRat)
        (fun i => (restrictMod intToRat).smul (r i) (m i)) =
        ratRing.mul (intToRat.toFun S) y₀ := by
      have hm : (fun i => (restrictMod intToRat).smul (r i) (m i)) =
          (fun i => (restrictMod intToRat).smul (intRing.mul (r i) (c i)) y₀) := by
        funext i
        change ratRing.mul (intToRat.toFun (r i)) (m i) =
          ratRing.mul (intToRat.toFun (intRing.mul (r i) (c i))) y₀
        rw [hm_eq i, intToRat.map_mul, ratRing.mul_assoc]
      rw [hm]
      exact finSumMod_intToRat_mul y₀ (fun i => intRing.mul (r i) (c i))
    rw [h1] at hsum
    have hexact : ratEquiv (ratPreMul ⟨S, 1, Nat.zero_lt_one⟩ ⟨1, D, hD⟩) ⟨0, 1, Nat.zero_lt_one⟩ :=
      Quotient.exact hsum
    change (S * 1) * Int.ofNat 1 = 0 * Int.ofNat (1 * D) at hexact
    have h1_eq : Int.ofNat 1 = 1 := rfl
    rw [h1_eq, Int.mul_one, Int.mul_one, Int.zero_mul] at hexact
    exact hexact

lemma intToRat_hasFiniteTorDim : HasFiniteTorDim intToRat :=
  ⟨0, HasFlatResOfLength.zero intToRat_isFlat⟩

/-! ## Part 3e, 3f, 3g: `ℚ` is Not Finite-Type, Pseudo-Coherent, or Perfect over `ℤ` -/

def HasPowDenom (D : Nat) (hD : 0 < D) (q : RatQ) : Prop :=
  ∃ (k : Nat) (z : Int), q = Quotient.mk ratSetoid ⟨z, D ^ k, Nat.pow_pos hD⟩

lemma int_pow_mod_succ (D : Nat) :
    ∀ k : Nat, ∃ c : Int, (Int.ofNat D) ^ k = c * Int.ofNat (D + 1) + (-1 : Int) ^ k
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := int_pow_mod_succ D k
    refine ⟨c * Int.ofNat D + (-1 : Int) ^ k, ?_⟩
    rw [Int.pow_succ, hc]
    have hD1 : Int.ofNat (D + 1) = Int.ofNat D + 1 := Int.natCast_succ D
    have hpow : (-1 : Int) ^ (k + 1) = (-1 : Int) ^ k * (-1) := Int.pow_succ (-1) k
    rw [hD1, hpow]
    let d : Int := Int.ofNat D
    let p : Int := (-1 : Int) ^ k
    have hp : p * (d + 1) + p * (-1) = p * d := by
      rw [Int.mul_add, Int.mul_one, Int.add_assoc, Int.mul_neg, Int.mul_one,
        Int.add_right_neg, Int.add_zero]
    calc (c * (d + 1) + p) * d
        = c * (d + 1) * d + p * d := Int.add_mul _ _ _
      _ = c * d * (d + 1) + p * d := by
            rw [Int.mul_assoc, Int.mul_comm (d + 1) d, ← Int.mul_assoc]
      _ = (c * d + p) * (d + 1) + p * (-1) := by
            rw [Int.add_mul, Int.add_assoc, ← hp]

lemma intToRat_not_finiteType : ¬ IsFiniteTypeAlg intToRat := by
  intro ⟨r, g, hg⟩
  classical
  let rep : Fin r → RatPre := fun i => Classical.choose (Quotient.exists_rep (g i))
  have hrep : ∀ i, Quotient.mk ratSetoid (rep i) = g i :=
    fun i => Classical.choose_spec (Quotient.exists_rep (g i))
  let D : Nat := prodDen rep
  have hD : 0 < D := prodDen_pos rep
  have hclosed : ∀ q, IsInSubalg intToRat g q → HasPowDenom D hD q := by
    intro q hq
    induction hq with
    | ofBase a =>
      refine ⟨0, a, ?_⟩
      apply Quotient.sound
      have hpow0 : ∀ z : Int, z * Int.ofNat (D ^ 0) = z * Int.ofNat 1 := fun z => by
        rw [Nat.pow_zero]
      exact hpow0 a
    | ofGen i =>
      refine ⟨1, (rep i).num * Int.ofNat (cofactor rep i), ?_⟩
      rw [← hrep i]
      apply Quotient.sound
      change (rep i).num * Int.ofNat (D ^ 1) =
        ((rep i).num * Int.ofNat (cofactor rep i)) * Int.ofNat (rep i).den
      rw [Nat.pow_one]
      have hDc : D = (rep i).den * cofactor rep i := (den_mul_cofactor rep i).symm
      have hmul : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
      rw [hDc, hmul (rep i).den (cofactor rep i)]
      ac_rfl
    | add _ _ ih₁ ih₂ =>
      obtain ⟨k₁, z₁, hq₁⟩ := ih₁
      obtain ⟨k₂, z₂, hq₂⟩ := ih₂
      refine ⟨k₁ + k₂, z₁ * Int.ofNat (D ^ k₂) + z₂ * Int.ofNat (D ^ k₁), ?_⟩
      rw [hq₁, hq₂]
      apply Quotient.sound
      change (z₁ * Int.ofNat (D ^ k₂) + z₂ * Int.ofNat (D ^ k₁)) * Int.ofNat (D ^ (k₁ + k₂)) =
        (z₁ * Int.ofNat (D ^ k₂) + z₂ * Int.ofNat (D ^ k₁)) * Int.ofNat (D ^ k₁ * D ^ k₂)
      rw [Nat.pow_add]
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨k₁, z₁, hq₁⟩ := ih₁
      obtain ⟨k₂, z₂, hq₂⟩ := ih₂
      refine ⟨k₁ + k₂, z₁ * z₂, ?_⟩
      rw [hq₁, hq₂]
      apply Quotient.sound
      change (z₁ * z₂) * Int.ofNat (D ^ (k₁ + k₂)) = (z₁ * z₂) * Int.ofNat (D ^ k₁ * D ^ k₂)
      rw [Nat.pow_add]
  let target : RatQ := Quotient.mk ratSetoid ⟨1, D + 1, Nat.succ_pos D⟩
  obtain ⟨k, z, htarget⟩ := hclosed target (hg target)
  have hexact : 1 * Int.ofNat (D ^ k) = z * Int.ofNat (D + 1) := Quotient.exact htarget
  obtain ⟨c, hc⟩ := int_pow_mod_succ D k
  have hcast : Int.ofNat (D ^ k) = (Int.ofNat D) ^ k := Int.natCast_pow D k
  rw [Int.one_mul, hcast] at hexact
  have hdiff : (z - c) * Int.ofNat (D + 1) = (-1 : Int) ^ k := by
    rw [Int.sub_mul, ← hexact, hc]
    omega
  have habs : ((z - c) * Int.ofNat (D + 1)).natAbs = ((-1 : Int) ^ k).natAbs :=
    congrArg Int.natAbs hdiff
  rw [Int.natAbs_mul, Int.natAbs_pow] at habs
  change (z - c).natAbs * (D + 1) = ((-1 : Int).natAbs) ^ k at habs
  simp only [Int.natAbs_neg, Int.natAbs_one, Nat.one_pow] at habs
  have hge : D + 1 ≥ 2 := by omega
  rcases Nat.eq_zero_or_pos (z - c).natAbs with hz | hz
  · rw [hz, Nat.zero_mul] at habs
    omega
  · have hmul_ge : (z - c).natAbs * (D + 1) ≥ 1 * 2 := Nat.mul_le_mul hz hge
    omega

lemma isFiniteTypeAlg_of_surj {A P B : CommRingData} {φ : RingHomData A B}
    {ι : RingHomData A P} {π : RingHomData P B}
    (hcomp : ∀ a, π.toFun (ι.toFun a) = φ.toFun a)
    (hft : IsFiniteTypeAlg ι) (hsurj : ∀ b, ∃ p, π.toFun p = b) :
    IsFiniteTypeAlg φ := by
  obtain ⟨r, g, hg⟩ := hft
  let g' : Fin r → B.carrier := fun i => π.toFun (g i)
  have hmap : ∀ p, IsInSubalg ι g p → IsInSubalg φ g' (π.toFun p) := by
    intro p hp
    induction hp with
    | ofBase a =>
      rw [hcomp a]
      exact IsInSubalg.ofBase a
    | ofGen i => exact IsInSubalg.ofGen i
    | add _ _ ih₁ ih₂ =>
      rw [π.map_add]
      exact IsInSubalg.add ih₁ ih₂
    | mul _ _ ih₁ ih₂ =>
      rw [π.map_mul]
      exact IsInSubalg.mul ih₁ ih₂
  refine ⟨r, g', fun b => ?_⟩
  obtain ⟨p, hp⟩ := hsurj b
  rw [← hp]
  exact hmap p (hg p)

lemma intToRat_not_pseudoCoherent : ¬ IsPseudoCoherentMap intToRat := by
  intro ⟨P, ι, π, hcomp, hft, hsurj, _⟩
  exact intToRat_not_finiteType (isFiniteTypeAlg_of_surj hcomp hft hsurj)

lemma intToRat_not_perfect : ¬ IsPerfectMap intToRat :=
  fun h => intToRat_not_pseudoCoherent h.1

end OMA.P_mo_135799

theorem OMA.solution : type_of% @OMA.S_mo_135799.main := by
  refine ⟨⟨OMA.P_mo_135799.part1a, OMA.P_mo_135799.part1b⟩,
    ⟨OMA.P_mo_135799.part2a, OMA.P_mo_135799.part2b⟩,
    ⟨OMA.P_mo_135799.intRing_isNoetherian,
     OMA.P_mo_135799.ratRing_isNoetherian,
     OMA.P_mo_135799.intToRat_isFlat,
     OMA.P_mo_135799.intToRat_hasFiniteTorDim,
     OMA.P_mo_135799.intToRat_not_finiteType,
     OMA.P_mo_135799.intToRat_not_pseudoCoherent,
     OMA.P_mo_135799.intToRat_not_perfect⟩⟩
