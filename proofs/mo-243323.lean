import OMAStatements.S_mo_243323
import Mathlib

open OMA.S_mo_243323

namespace OMA.P_mo_243323

variable {V M : SmallCat} (E : EnrichedM6 V M)
variable {A B X Y : M.Obj} (i : M.Hom A B) {K L : V.Obj} (j : V.Hom K L) (p : M.Hom X Y)

def TL : Prop :=
  ∀ (u : M.Hom (E.tensObj A L) X) (v : M.Hom (E.tensObj B K) X)
    (w : M.Hom (E.tensObj B L) Y),
    M.comp u (E.tensMapR A j) = M.comp v (E.tensMapL i K) →
    M.comp p u = M.comp w (E.tensMapL i L) →
    M.comp p v = M.comp w (E.tensMapR B j) →
    ∃ d : M.Hom (E.tensObj B L) X,
      M.comp d (E.tensMapL i L) = u ∧ M.comp d (E.tensMapR B j) = v ∧ M.comp p d = w

lemma poEquiv (po : PushoutSquare M (E.tensMapR A j) (E.tensMapL i K)) :
    HasLLP M (pushoutProdMap E i j po) p ↔ TL E i j p := by
  have hl := po.isPushout.desc_left (E.tensMapL i L) (E.tensMapR B j) (E.tens_interchange i j)
  have hr := po.isPushout.desc_right (E.tensMapL i L) (E.tensMapR B j) (E.tens_interchange i j)
  change M.comp (pushoutProdMap E i j po) po.inl = _ at hl
  change M.comp (pushoutProdMap E i j po) po.inr = _ at hr
  have ext {Z : M.Obj} (a b : M.Hom po.apex Z)
      (h1 : M.comp a po.inl = M.comp b po.inl) (h2 : M.comp a po.inr = M.comp b po.inr) : a = b := by
    have h : M.comp (M.comp b po.inl) (E.tensMapR A j) = M.comp (M.comp b po.inr) (E.tensMapL i K) := by
      rw [← M.comp_assoc, ← M.comp_assoc, po.isPushout.comm]
    exact (po.isPushout.uniq _ _ h a h1 h2).trans (po.isPushout.uniq _ _ h b rfl rfl).symm
  constructor
  · intro h u v w huv hu hv
    let t := po.isPushout.desc u v huv
    have ht : M.comp p t = M.comp w (pushoutProdMap E i j po) := by
      apply ext <;> simp only [← M.comp_assoc, hl, hr, t, po.isPushout.desc_left, po.isPushout.desc_right, hu, hv]
    obtain ⟨d⟩ := h ⟨t, w, ht⟩
    refine ⟨d.diag, ?_, ?_, d.bot_comm⟩
    · rw [← hl, M.comp_assoc, d.top_comm]; exact po.isPushout.desc_left u v huv
    · rw [← hr, M.comp_assoc, d.top_comm]; exact po.isPushout.desc_right u v huv
  · intro h q
    have huv : M.comp (M.comp q.top po.inl) (E.tensMapR A j) =
        M.comp (M.comp q.top po.inr) (E.tensMapL i K) := by
      rw [← M.comp_assoc, ← M.comp_assoc, po.isPushout.comm]
    have hu : M.comp p (M.comp q.top po.inl) = M.comp q.bot (E.tensMapL i L) := by
      rw [M.comp_assoc, q.comm, ← M.comp_assoc, hl]
    have hv : M.comp p (M.comp q.top po.inr) = M.comp q.bot (E.tensMapR B j) := by
      rw [M.comp_assoc, q.comm, ← M.comp_assoc, hr]
    obtain ⟨d, hd1, hd2, hd3⟩ := h _ _ _ huv hu hv
    exact ⟨⟨d, ext _ _ (by rw [← M.comp_assoc, hl, hd1]) (by rw [← M.comp_assoc, hr, hd2]), hd3⟩⟩

lemma homEquiv (pb : PullbackSquare V (E.homMapR A p) (E.homMapL i Y)) :
    HasLLP V j (pullbackHomMap E i p pb) ↔ TL E i j p := by
  have hl := pb.isPullback.lift_left (E.homMapL i X) (E.homMapR B p) (E.hom_interchange i p).symm
  have hr := pb.isPullback.lift_right (E.homMapL i X) (E.homMapR B p) (E.hom_interchange i p).symm
  change V.comp pb.fst (pullbackHomMap E i p pb) = _ at hl
  change V.comp pb.snd (pullbackHomMap E i p pb) = _ at hr
  have ext {Z : V.Obj} (a b : V.Hom Z pb.apex)
      (h1 : V.comp pb.fst a = V.comp pb.fst b) (h2 : V.comp pb.snd a = V.comp pb.snd b) : a = b := by
    have h : V.comp (E.homMapR A p) (V.comp pb.fst b) = V.comp (E.homMapL i Y) (V.comp pb.snd b) := by
      rw [V.comp_assoc, V.comp_assoc, pb.isPullback.comm]
    exact (pb.isPullback.uniq _ _ h a h1 h2).trans (pb.isPullback.uniq _ _ h b rfl rfl).symm
  constructor
  · intro h u v w huv hu hv
    have hc : V.comp (E.homMapR A p) (E.adjTensHom A X L u) =
        V.comp (E.homMapL i Y) (E.adjTensHom B Y L w) := by
      rw [← E.adjTensHom_nat_Y, ← E.adjTensHom_nat_X, hu]
    let b := pb.isPullback.lift _ _ hc
    have hb1 : V.comp pb.fst b = E.adjTensHom A X L u := pb.isPullback.lift_left _ _ hc
    have hb2 : V.comp pb.snd b = E.adjTensHom B Y L w := pb.isPullback.lift_right _ _ hc
    have hs : V.comp (pullbackHomMap E i p pb) (E.adjTensHom B X K v) = V.comp b j := by
      apply ext
      · rw [V.comp_assoc pb.fst _ _, hl, V.comp_assoc pb.fst b j, hb1, ← E.adjTensHom_nat_X i v, ← E.adjTensHom_nat_K j u, huv]
      · rw [V.comp_assoc pb.snd _ _, hr, V.comp_assoc pb.snd b j, hb2, ← E.adjTensHom_nat_Y p v, ← E.adjTensHom_nat_K j w, hv]
    obtain ⟨d⟩ := h ⟨_, b, hs⟩
    refine ⟨(E.adjTensHom B X L).symm d.diag, ?_, ?_, ?_⟩
    · apply (E.adjTensHom A X L).injective
      rw [E.adjTensHom_nat_X, Equiv.apply_symm_apply, ← hl, ← V.comp_assoc, d.bot_comm]; exact hb1
    · apply (E.adjTensHom B X K).injective
      rw [E.adjTensHom_nat_K, Equiv.apply_symm_apply]; exact d.top_comm
    · apply (E.adjTensHom B Y L).injective
      rw [E.adjTensHom_nat_Y, Equiv.apply_symm_apply, ← hr, ← V.comp_assoc, d.bot_comm]; exact hb2
  · intro h q
    let u := (E.adjTensHom A X L).symm (V.comp pb.fst q.bot)
    let v := (E.adjTensHom B X K).symm q.top
    let w := (E.adjTensHom B Y L).symm (V.comp pb.snd q.bot)
    have huv : M.comp u (E.tensMapR A j) = M.comp v (E.tensMapL i K) := by
      apply (E.adjTensHom A X K).injective
      rw [E.adjTensHom_nat_K j u, E.adjTensHom_nat_X i v]
      simp only [u, v, Equiv.apply_symm_apply]
      rw [← V.comp_assoc, ← q.comm, V.comp_assoc, hl]
    have hu : M.comp p u = M.comp w (E.tensMapL i L) := by
      apply (E.adjTensHom A Y L).injective
      rw [E.adjTensHom_nat_Y p u, E.adjTensHom_nat_X i w]
      simp only [u, w, Equiv.apply_symm_apply, V.comp_assoc, pb.isPullback.comm]
    have hv : M.comp p v = M.comp w (E.tensMapR B j) := by
      apply (E.adjTensHom B Y K).injective
      rw [E.adjTensHom_nat_Y p v, E.adjTensHom_nat_K j w]
      simp only [v, w, Equiv.apply_symm_apply]
      rw [← V.comp_assoc, ← q.comm, V.comp_assoc, hr]
    obtain ⟨d, h1, h2, h3⟩ := h u v w huv hu hv
    refine ⟨⟨E.adjTensHom B X L d, ?_, ?_⟩⟩
    · rw [← E.adjTensHom_nat_K, h2]; exact Equiv.apply_symm_apply _ _
    · apply ext
      · rw [V.comp_assoc, hl, ← E.adjTensHom_nat_X, h1]; exact Equiv.apply_symm_apply _ _
      · rw [V.comp_assoc, hr, ← E.adjTensHom_nat_Y, h3]; exact Equiv.apply_symm_apply _ _

lemma cotEquiv (pb : PullbackSquare M (E.cotMapL p K) (E.cotMapR Y j)) :
    HasLLP M i (pullbackCotMap E j p pb) ↔ TL E i j p := by
  have hl := pb.isPullback.lift_left (E.cotMapR X j) (E.cotMapL p L) (E.cot_interchange p j)
  have hr := pb.isPullback.lift_right (E.cotMapR X j) (E.cotMapL p L) (E.cot_interchange p j)
  change M.comp pb.fst (pullbackCotMap E j p pb) = _ at hl
  change M.comp pb.snd (pullbackCotMap E j p pb) = _ at hr
  have ext {Z : M.Obj} (a b : M.Hom Z pb.apex)
      (h1 : M.comp pb.fst a = M.comp pb.fst b) (h2 : M.comp pb.snd a = M.comp pb.snd b) : a = b := by
    have h : M.comp (E.cotMapL p K) (M.comp pb.fst b) = M.comp (E.cotMapR Y j) (M.comp pb.snd b) := by
      rw [M.comp_assoc, M.comp_assoc, pb.isPullback.comm]
    exact (pb.isPullback.uniq _ _ h a h1 h2).trans (pb.isPullback.uniq _ _ h b rfl rfl).symm
  constructor
  · intro h u v w huv hu hv
    have hc : M.comp (E.cotMapL p K) (E.adjTensCot B X K v) =
        M.comp (E.cotMapR Y j) (E.adjTensCot B Y L w) := by
      rw [← E.adjTensCot_nat_Y, ← E.adjTensCot_nat_K, hv]
    let b := pb.isPullback.lift _ _ hc
    have hb1 : M.comp pb.fst b = E.adjTensCot B X K v := pb.isPullback.lift_left _ _ hc
    have hb2 : M.comp pb.snd b = E.adjTensCot B Y L w := pb.isPullback.lift_right _ _ hc
    have hs : M.comp (pullbackCotMap E j p pb) (E.adjTensCot A X L u) = M.comp b i := by
      apply ext
      · rw [M.comp_assoc, hl, M.comp_assoc, hb1, ← E.adjTensCot_nat_K, ← E.adjTensCot_nat_X, huv]
      · rw [M.comp_assoc, hr, M.comp_assoc, hb2, ← E.adjTensCot_nat_Y, ← E.adjTensCot_nat_X, hu]
    obtain ⟨d⟩ := h ⟨_, b, hs⟩
    refine ⟨(E.adjTensCot B X L).symm d.diag, ?_, ?_, ?_⟩
    · apply (E.adjTensCot A X L).injective
      rw [E.adjTensCot_nat_X, Equiv.apply_symm_apply]; exact d.top_comm
    · apply (E.adjTensCot B X K).injective
      rw [E.adjTensCot_nat_K, Equiv.apply_symm_apply, ← hl, ← M.comp_assoc, d.bot_comm]; exact hb1
    · apply (E.adjTensCot B Y L).injective
      rw [E.adjTensCot_nat_Y, Equiv.apply_symm_apply, ← hr, ← M.comp_assoc, d.bot_comm]; exact hb2
  · intro h q
    let u := (E.adjTensCot A X L).symm q.top
    let v := (E.adjTensCot B X K).symm (M.comp pb.fst q.bot)
    let w := (E.adjTensCot B Y L).symm (M.comp pb.snd q.bot)
    have huv : M.comp u (E.tensMapR A j) = M.comp v (E.tensMapL i K) := by
      apply (E.adjTensCot A X K).injective
      simp only [E.adjTensCot_nat_K, E.adjTensCot_nat_X, u, v, Equiv.apply_symm_apply]
      rw [← M.comp_assoc, ← q.comm, M.comp_assoc, hl]
    have hu : M.comp p u = M.comp w (E.tensMapL i L) := by
      apply (E.adjTensCot A Y L).injective
      rw [E.adjTensCot_nat_Y p u, E.adjTensCot_nat_X i w]
      simp only [u, w, Equiv.apply_symm_apply]
      rw [← M.comp_assoc, ← q.comm, M.comp_assoc, hr]
    have hv : M.comp p v = M.comp w (E.tensMapR B j) := by
      apply (E.adjTensCot B Y K).injective
      rw [E.adjTensCot_nat_Y p v, E.adjTensCot_nat_K j w]
      simp only [v, w, Equiv.apply_symm_apply, M.comp_assoc, pb.isPullback.comm]
    obtain ⟨d, h1, h2, h3⟩ := h u v w huv hu hv
    refine ⟨⟨E.adjTensCot B X L d, ?_, ?_⟩⟩
    · rw [← E.adjTensCot_nat_X, h1]; exact Equiv.apply_symm_apply _ _
    · apply ext
      · rw [M.comp_assoc, hl, ← E.adjTensCot_nat_K, h2]; exact Equiv.apply_symm_apply _ _
      · rw [M.comp_assoc, hr, ← E.adjTensCot_nat_Y, h3]; exact Equiv.apply_symm_apply _ _


lemma cofChar {C : SmallCat} (MC : ModelCat C) {A B} (f : C.Hom A B) :
    MC.Cof f ↔ ∀ {X Y} (g : C.Hom X Y), MC.Fib g ∧ MC.WE g → HasLLP C f g := by
  rw [← MC.cof_eq, MC.wfs_cof_tfib.left_char]
  simp only [MC.tfib_eq]

lemma tcofChar {C : SmallCat} (MC : ModelCat C) {A B} (f : C.Hom A B) :
    (MC.Cof f ∧ MC.WE f) ↔ ∀ {X Y} (g : C.Hom X Y), MC.Fib g → HasLLP C f g := by
  rw [← MC.tcof_eq, MC.wfs_tcof_fib.left_char]
  simp only [MC.fib_eq]

lemma fibChar {C : SmallCat} (MC : ModelCat C) {X Y} (g : C.Hom X Y) :
    MC.Fib g ↔ ∀ {A B} (f : C.Hom A B), MC.Cof f ∧ MC.WE f → HasLLP C f g := by
  rw [← MC.fib_eq, MC.wfs_tcof_fib.right_char]
  simp only [MC.tcof_eq]

lemma tfibChar {C : SmallCat} (MC : ModelCat C) {X Y} (g : C.Hom X Y) :
    (MC.Fib g ∧ MC.WE g) ↔ ∀ {A B} (f : C.Hom A B), MC.Cof f → HasLLP C f g := by
  rw [← MC.tfib_eq, MC.wfs_cof_tfib.right_char]
  simp only [MC.cof_eq]

lemma m7Hom (MV : ModelCat V) (MM : ModelCat M) (hp : HasPushouts M) (hh : HasPullbacks V) :
    SatisfiesM7_PushoutProd MV MM E ↔ SatisfiesM7_PullbackHom MV MM E := by
  constructor
  · intro h A B X Y i p pb hi hp'
    have aux (K L : V.Obj) (j : V.Hom K L) (hj : MV.Cof j) (hw : MM.WE i ∨ MV.WE j ∨ MM.WE p) :
        HasLLP V j (pullbackHomMap E i p pb) := by
      obtain ⟨po⟩ := hp (E.tensMapR A j) (E.tensMapL i K)
      obtain ⟨hc, ht⟩ := h i j po hi hj
      apply (homEquiv E i j p pb).2
      apply (poEquiv E i j p po).1
      rcases hw with hw | hw | hw
      · exact (tcofChar MM _).1 ⟨hc, ht (Or.inl hw)⟩ p hp'
      · exact (tcofChar MM _).1 ⟨hc, ht (Or.inr hw)⟩ p hp'
      · exact (cofChar MM _).1 hc p ⟨hp', hw⟩
    exact ⟨(fibChar MV _).2 (fun j hj => aux _ _ j hj.1 (Or.inr (Or.inl hj.2))),
      fun h' => ((tfibChar MV _).2 (fun j hj => aux _ _ j hj (by tauto))).2⟩
  · intro h A B i K L j po hi hj
    have aux (X Y : M.Obj) (p : M.Hom X Y) (hf : MM.Fib p) (hw : MM.WE i ∨ MV.WE j ∨ MM.WE p) :
        HasLLP M (pushoutProdMap E i j po) p := by
      obtain ⟨pb⟩ := hh (E.homMapR A p) (E.homMapL i Y)
      obtain ⟨hc, ht⟩ := h i p pb hi hf
      apply (poEquiv E i j p po).2
      apply (homEquiv E i j p pb).1
      rcases hw with hw | hw | hw
      · exact (tfibChar MV _).1 ⟨hc, ht (Or.inl hw)⟩ j hj
      · exact (fibChar MV _).1 hc j ⟨hj, hw⟩
      · exact (tfibChar MV _).1 ⟨hc, ht (Or.inr hw)⟩ j hj
    exact ⟨(cofChar MM _).2 (fun p hp => aux _ _ p hp.1 (Or.inr (Or.inr hp.2))),
      fun h' => ((tcofChar MM _).2 (fun p hp => aux _ _ p hp (by tauto))).2⟩

lemma m7Cot (MV : ModelCat V) (MM : ModelCat M) (hp : HasPushouts M) (hh : HasPullbacks M) :
    SatisfiesM7_PushoutProd MV MM E ↔ SatisfiesM7_PullbackCot MV MM E := by
  constructor
  · intro h K L j X Y p pb hj hp'
    have aux (A B : M.Obj) (i : M.Hom A B) (hi : MM.Cof i) (hw : MM.WE i ∨ MV.WE j ∨ MM.WE p) :
        HasLLP M i (pullbackCotMap E j p pb) := by
      obtain ⟨po⟩ := hp (E.tensMapR A j) (E.tensMapL i K)
      obtain ⟨hc, ht⟩ := h i j po hi hj
      apply (cotEquiv E i j p pb).2
      apply (poEquiv E i j p po).1
      rcases hw with hw | hw | hw
      · exact (tcofChar MM _).1 ⟨hc, ht (Or.inl hw)⟩ p hp'
      · exact (tcofChar MM _).1 ⟨hc, ht (Or.inr hw)⟩ p hp'
      · exact (cofChar MM _).1 hc p ⟨hp', hw⟩
    exact ⟨(fibChar MM _).2 (fun i hi => aux _ _ i hi.1 (Or.inl hi.2)),
      fun h' => ((tfibChar MM _).2 (fun i hi => aux _ _ i hi (by tauto))).2⟩
  · intro h A B i K L j po hi hj
    have aux (X Y : M.Obj) (p : M.Hom X Y) (hf : MM.Fib p) (hw : MM.WE i ∨ MV.WE j ∨ MM.WE p) :
        HasLLP M (pushoutProdMap E i j po) p := by
      obtain ⟨pb⟩ := hh (E.cotMapL p K) (E.cotMapR Y j)
      obtain ⟨hc, ht⟩ := h j p pb hj hf
      apply (poEquiv E i j p po).2
      apply (cotEquiv E i j p pb).1
      rcases hw with hw | hw | hw
      · exact (fibChar MM _).1 hc i ⟨hi, hw⟩
      · exact (tfibChar MM _).1 ⟨hc, ht (Or.inl hw)⟩ i hi
      · exact (tfibChar MM _).1 ⟨hc, ht (Or.inr hw)⟩ i hi
    exact ⟨(cofChar MM _).2 (fun p hp => aux _ _ p hp.1 (Or.inr (Or.inr hp.2))),
      fun h' => ((tcofChar MM _).2 (fun p hp => aux _ _ p hp (by tauto))).2⟩

def homTermR (X : M.Obj) {T : M.Obj} (h : IsTerminal M T) : IsTerminal V (E.homObj X T) where
  toTerm K := E.adjTensHom X T K (h.toTerm _)
  uniq f := by
    have eq := h.uniq ((E.adjTensHom X T _).symm f)
    simpa using congrArg (E.adjTensHom X T _) eq

def homTermL {I : M.Obj} (h : IsInitial M I) (Y : M.Obj) : IsTerminal V (E.homObj I Y) where
  toTerm K := E.adjTensHom I Y K ((E.adjTensCot I Y K).symm (h.fromInit _))
  uniq f := by
    have eq := h.uniq (E.adjTensCot I Y _ ((E.adjTensHom I Y _).symm f))
    have eq' := congrArg (fun t => E.adjTensHom I Y _ ((E.adjTensCot I Y _).symm t)) eq
    simpa using eq'

def terminalPB {C : SmallCat} {A B D : C.Obj} (f : C.Hom A D) (g : C.Hom B D)
    (hb : IsTerminal C B) (hd : IsTerminal C D) : PullbackSquare C f g where
  apex := A
  fst := C.id A
  snd := hb.toTerm A
  isPullback := {
    comm := (hd.uniq _).trans (hd.uniq _).symm
    lift := fun u _ _ => u
    lift_left := fun u _ _ => C.id_comp u
    lift_right := fun _ _ _ => (hb.uniq _).trans (hb.uniq _).symm
    uniq := fun u _ _ m hm _ => (C.id_comp m).symm.trans hm }

def terminalPB' {C : SmallCat} {A B D : C.Obj} (f : C.Hom A D) (g : C.Hom B D)
    (ha : IsTerminal C A) (hd : IsTerminal C D) : PullbackSquare C f g where
  apex := B
  fst := ha.toTerm B
  snd := C.id B
  isPullback := {
    comm := (hd.uniq _).trans (hd.uniq _).symm
    lift := fun _ v _ => v
    lift_left := fun _ _ _ => (ha.uniq _).trans (ha.uniq _).symm
    lift_right := fun _ v _ => C.id_comp v
    uniq := fun _ v _ m _ hm => (C.id_comp m).symm.trans hm }

lemma termPBMap (MV : ModelCat V) (MM : ModelCat M) (h : SatisfiesM7_PullbackHom MV MM E)
    {X X' : M.Obj} (f : M.Hom X X') (Y : M.Obj) (hf : MM.Cof f) (hy : IsFibrant MM Y) :
    MV.Fib (E.homMapL f Y) ∧ (MM.WE f → MV.WE (E.homMapL f Y)) := by
  let p := MM.term.isTerminal.toTerm Y
  let pb := terminalPB (E.homMapR X p) (E.homMapL f MM.term.obj)
    (homTermR E X' MM.term.isTerminal) (homTermR E X MM.term.isTerminal)
  have eq : pullbackHomMap E f p pb = E.homMapL f Y := rfl
  obtain ⟨h1,h2⟩ := h f p pb hf hy
  rw [eq] at h1 h2
  exact ⟨h1, fun hw => h2 (Or.inl hw)⟩

lemma initPBMap (MV : ModelCat V) (MM : ModelCat M) (h : SatisfiesM7_PullbackHom MV MM E)
    (X : M.Obj) {Y Y' : M.Obj} (p : M.Hom Y Y') (hx : IsCofibrant MM X) (hp : MM.Fib p) :
    MV.Fib (E.homMapR X p) ∧ (MM.WE p → MV.WE (E.homMapR X p)) := by
  let f := MM.init.isInitial.fromInit X
  let pb := terminalPB' (E.homMapR MM.init.obj p) (E.homMapL f Y')
    (homTermL E MM.init.isInitial Y) (homTermL E MM.init.isInitial Y')
  have eq : pullbackHomMap E f p pb = E.homMapR X p := rfl
  obtain ⟨h1,h2⟩ := h f p pb hx hp
  rw [eq] at h1 h2
  exact ⟨h1, fun hw => h2 (Or.inr hw)⟩

lemma terminalFib {C : SmallCat} (MC : ModelCat C) {X T : C.Obj}
    (h : IsTerminal C T) (f : C.Hom X T) (hf : MC.Fib f) : IsFibrant MC X := by
  apply (fibChar MC _).2
  intro A B i hi q
  let q' : LiftingProblem C i f := ⟨q.top, h.toTerm B, (h.uniq _).trans (h.uniq _).symm⟩
  obtain ⟨d⟩ := (fibChar MC f).1 hf i hi q'
  exact ⟨⟨d.diag, d.top_comm, (MC.term.isTerminal.uniq _).trans (MC.term.isTerminal.uniq _).symm⟩⟩


def boxEquiv (m n : Nat) :
    BoxHom m n ≃ {f : Fin n → Sum Bool (Fin m) // ∀ (k1 k2 : Fin n) (i1 i2 : Fin m),
      k1.val < k2.val → f k1 = Sum.inr i1 → f k2 = Sum.inr i2 → i1.val < i2.val} where
  toFun f := ⟨f.coord, f.mono⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance boxFintype (m n : Nat) : Fintype (BoxHom m n) :=
  Fintype.ofEquiv _ (boxEquiv m n).symm

lemma boxCard1 : Fintype.card (BoxHom 1 1) = 3 := by decide +kernel
lemma boxCard2 : Fintype.card (BoxHom 1 2) = 8 := by decide +kernel

lemma cubeObstruction :
    Nonempty ((cubicalProd (stdCube 1) (stdCube 1)).obj 1 ≃ Fin 9) ∧
    Nonempty ((stdCube 2).obj 1 ≃ Fin 8) ∧
    IsEmpty (CubicalIso (cubicalProd (stdCube 1) (stdCube 1)) (stdCube 2)) := by
  have h1 : Fintype.card (BoxHom 1 1 × BoxHom 1 1) = 9 := by
    rw [Fintype.card_prod, boxCard1]
  refine ⟨⟨Fintype.equivFinOfCardEq (α := BoxHom 1 1 × BoxHom 1 1) h1⟩, ⟨Fintype.equivFinOfCardEq (α := BoxHom 1 2) boxCard2⟩, ⟨?_⟩⟩
  intro e
  let q : (BoxHom 1 1 × BoxHom 1 1) ≃ BoxHom 1 2 :=
    ⟨e.hom.app 1, e.inv.app 1, e.hom_inv 1, e.inv_hom 1⟩
  have h := Fintype.card_congr q
  rw [h1, boxCard2] at h
  omega

lemma twoUnique {a b : twoCat.Obj} (f g : twoCat.Hom a b) : f = g :=
  congrArg PLift.up (Subsingleton.elim _ _)

lemma twoEq {a b : twoCat.Obj} (f : twoCat.Hom a b) (g : twoCat.Hom b a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim f.down | exact False.elim g.down

lemma twoLLP {A B X Y : twoCat.Obj} (i : twoCat.Hom A B) (p : twoCat.Hom X Y) :
    HasLLP twoCat i p ↔ A = B ∨ X = Y := by
  constructor
  · intro h
    cases A <;> cases B <;> cases X <;> cases Y <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact False.elim i.down
      | exact False.elim p.down
      | (obtain ⟨d⟩ := h ⟨twoCat.id false, twoCat.id true, twoUnique _ _⟩
         exact False.elim d.diag.down)
  · rintro (h | h) q
    · subst B
      exact ⟨⟨q.top, twoUnique _ _, twoUnique _ _⟩⟩
    · subst Y
      exact ⟨⟨q.bot, twoUnique _ _, twoUnique _ _⟩⟩

def allEqWFS : WFS twoCat where
  L := fun _ => True
  R := fun {a b} _ => a = b
  left_char f := by
    constructor
    · intro _ X Y g h
      exact (twoLLP f g).2 (Or.inr h)
    · intro _; trivial
  right_char f := by
    constructor
    · intro h A B g _
      exact (twoLLP g f).2 (Or.inr h)
    · intro h
      exact ((twoLLP twoStep f).1 (h twoStep trivial)).resolve_left (fun h => Bool.noConfusion h)
  factor f := ⟨_, f, twoCat.id _, trivial, rfl, twoCat.id_comp f⟩

def eqAllWFS : WFS twoCat where
  L := fun {a b} _ => a = b
  R := fun _ => True
  left_char f := by
    constructor
    · intro h X Y g _
      exact (twoLLP f g).2 (Or.inl h)
    · intro h
      exact ((twoLLP f twoStep).1 (h twoStep trivial)).resolve_right (fun h => Bool.noConfusion h)
  right_char f := by
    constructor
    · intro _ A B g h
      exact (twoLLP g f).2 (Or.inl h)
    · intro _; trivial
  factor f := ⟨_, twoCat.id _, f, rfl, trivial, twoCat.comp_id f⟩

def twoInit : HasInitial twoCat :=
  ⟨false, ⟨fun a => by cases a <;> exact ⟨trivial⟩, fun _ => twoUnique _ _⟩⟩

def twoTerm : HasTerminal twoCat :=
  ⟨true, ⟨fun a => by cases a <;> exact ⟨trivial⟩, fun _ => twoUnique _ _⟩⟩

def posModel : ModelCat twoCat where
  Cof := fun _ => True
  Fib := fun _ => True
  WE := fun {a b} _ => a = b
  init := twoInit
  term := twoTerm
  wfs_cof_tfib := allEqWFS
  wfs_tcof_fib := eqAllWFS
  cof_eq _ := Iff.rfl
  tfib_eq _ := ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  tcof_eq _ := ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  fib_eq _ := Iff.rfl
  we_id _ := rfl
  we_comp _ _ h1 h2 := h1.trans h2
  we_left_cancel _ _ h1 h2 := h2.trans h1.symm
  we_right_cancel _ _ h1 h2 := h1.symm.trans h2

def negModel : ModelCat twoCat where
  Cof := fun _ => True
  Fib := fun {a b} _ => a = b
  WE := fun _ => True
  init := twoInit
  term := twoTerm
  wfs_cof_tfib := allEqWFS
  wfs_tcof_fib := allEqWFS
  cof_eq _ := Iff.rfl
  tfib_eq _ := ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  tcof_eq _ := ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  fib_eq _ := Iff.rfl
  we_id _ := trivial
  we_comp _ _ _ _ := trivial
  we_left_cancel _ _ _ _ := trivial
  we_right_cancel _ _ _ _ := trivial

lemma posPO : SatisfiesM7_PushoutProd posModel posModel twoEnriched := by
  intro A B i K L j po _ _
  refine ⟨trivial, ?_⟩
  rintro (hi | hj)
  · change A = B at hi
    subst B
    exact twoEq (pushoutProdMap twoEnriched i j po) po.inl
  · change K = L at hj
    subst L
    exact twoEq (pushoutProdMap twoEnriched i j po) po.inr

lemma posPH : SatisfiesM7_PullbackHom posModel posModel twoEnriched := by
  intro A B X Y i p pb _ _
  refine ⟨trivial, ?_⟩
  rintro (hi | hp)
  · change A = B at hi
    subst B
    exact twoEq (pullbackHomMap twoEnriched i p pb) pb.fst
  · change X = Y at hp
    subst Y
    exact twoEq (pullbackHomMap twoEnriched i p pb) pb.snd

lemma posPC : SatisfiesM7_PullbackCot posModel posModel twoEnriched := by
  intro K L j X Y p pb _ _
  refine ⟨trivial, ?_⟩
  rintro (hj | hp)
  · change K = L at hj
    subst L
    exact twoEq (pullbackCotMap twoEnriched j p pb) pb.fst
  · change X = Y at hp
    subst Y
    exact twoEq (pullbackCotMap twoEnriched j p pb) pb.snd

def stepPO : PushoutSquare twoCat (twoEnriched.tensMapR false twoStep)
    (twoEnriched.tensMapL twoStep false) where
  apex := false
  inl := twoCat.id false
  inr := twoCat.id false
  isPushout := {
    comm := twoUnique _ _
    desc := fun u _ _ => u
    desc_left := fun _ _ _ => twoUnique _ _
    desc_right := fun _ _ _ => twoUnique _ _
    uniq := fun _ _ _ _ _ _ => twoUnique _ _ }

def stepPB : PullbackSquare twoCat (twoEnriched.homMapR false twoStep)
    (twoEnriched.homMapL twoStep true) where
  apex := true
  fst := twoCat.id true
  snd := twoCat.id true
  isPullback := {
    comm := twoUnique _ _
    lift := fun u _ _ => u
    lift_left := fun _ _ _ => twoUnique _ _
    lift_right := fun _ _ _ => twoUnique _ _
    uniq := fun _ _ _ _ _ _ => twoUnique _ _ }

lemma negPO : ¬ SatisfiesM7_PushoutProd negModel posModel twoEnriched := by
  intro h
  exact Bool.noConfusion ((h twoStep twoStep stepPO trivial trivial).2 (Or.inr trivial))

lemma negPH : ¬ SatisfiesM7_PullbackHom negModel posModel twoEnriched := by
  intro h
  exact Bool.noConfusion (h twoStep twoStep stepPB trivial trivial).1
end OMA.P_mo_243323

open OMA.P_mo_243323

theorem OMA.solution : type_of% @OMA.S_mo_243323.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros V M E A B X Y i K L j p po pbH pbC
    exact ⟨(poEquiv E i j p po).trans (homEquiv E i j p pbH).symm,
      (poEquiv E i j p po).trans (cotEquiv E i j p pbC).symm⟩
  · intro V M MV MM E hp hh hc
    exact ⟨m7Hom E MV MM hp hh, m7Cot E MV MM hp hc⟩
  · intro V M MV MM E h
    refine ⟨?_, ?_, ?_⟩
    · intro X Y hx hy
      exact terminalFib MV (homTermR E X MM.term.isTerminal) _ (initPBMap E MV MM h X _ hx hy).1
    · intro X X' f Y hf hw hy
      obtain ⟨a,b⟩ := termPBMap E MV MM h f Y hf hy
      exact ⟨a,b hw⟩
    · intro X Y Y' p hx hp hw
      obtain ⟨a,b⟩ := initPBMap E MV MM h X p hx hp
      exact ⟨a,b hw⟩
  · exact cubeObstruction
  · exact ⟨posModel, negModel, fun h => Bool.noConfusion h, posPO, posPH, posPC, trivial, trivial, trivial,
      negPO, negPH, fun h => Bool.noConfusion h⟩
