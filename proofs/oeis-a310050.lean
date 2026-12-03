import OMAStatements.S_oeis_a310050

namespace OMA.S_oeis_a310050






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 12

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 57325603972873164
  | 1 => 42934316464375944
  | 2 => 47738156064667511
  | 3 => 62448443946453146
  | 4 => 57645850457032585
  | 5 => 52842157456053880
  | 6 => 48038395735598711
  | 7 => 42933143653161369
  | 8 => 52860922168100200
  | 9 => 57664615169078905
  | 10 => 62449616472455050
  | 11 => 48057156152677735
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 14) : ℤ := tget 19235594291619412 4 8 i.val

def Bc (i : Fin 14) : ℤ := tget 43573494031856454 4 8 i.val

def Cc (s : Fin 12) (i : Fin 14) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 14) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)) (pot v 12)) (pot v 13)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F12 (v : V) : pot v 12 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F13 (v : V) : pot v 13 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 14) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v, le_F12 v, le_F13 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) (h12 : pot v 12 ≤ t) (h13 : pot v 13 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩) ⟨12, rfl⟩) ⟨13, rfl⟩

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0N (s : Fin 12) : ℕ := tgetN 632319980783295157 5 s.val

def R0c (s : Fin 12) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
the others follow by the symmetry sig. -/
def repB (s : Fin 12) (t : Fin 14) : Bool := decide (tgetN 22834569371785849366362311747606619600100392959 1 (s.val * 14 + t.val) = 1)

def repC (s : Fin 12) : Bool := decide (tgetN 1311 1 s.val = 1)

/-- A symmetry of order 2 of the graph that fixes v0 and permutes the potentials:
(x, y, s) ↦ ((-1) x + 0 y + tauX s, 0 x + 1 y + tauY s, piS s), and potential t goes to rhoP t. -/
def piS (s : Fin 12) : Fin 12 := ⟨tgetN 188604953747991 4 s.val % 12, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 12) : ℤ := tget 168884986026121 4 8 s.val

def tauY (s : Fin 12) : ℤ := tget 150119987579016 4 8 s.val

def rhoP (t : Fin 14) : Fin 14 := ⟨tgetN 29143293573014341 4 t.val % 14, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  ((-1) * v.1 + 0 * v.2.1 + tauX v.2.2, 0 * v.1 + 1 * v.2.1 + tauY v.2.2, piS v.2.2)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 12 × Fin 12 × ℤ × ℤ) (j : Fin 14) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 12 × Fin 12 × ℤ × ℤ) (j : Fin 14) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 12) (a1 b1 a2 b2 a3 b3 i0 : Fin 14) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- The neighbor slots of potential t: slots 0 and 1 on the side of the previous potentials and
slots 2 and 3 on the side of the next ones, nearest first; unused slots hold t itself. -/
def nb (t : Fin 14) (k : Fin 4) : Fin 14 :=
  ⟨(tget 21995790118890912616147352647045813426963008375828233873597783867853 4 0 (t.val * 4 + k.val)).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 14) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 14) : Bool := decide (tget 1581 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 14) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 14 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 14) (f : ℕ) : ℤ := tget 604366744233595572729060690806042452351798906201398324879184568527030358783028722185369486991816210798024056575034520941317692352019034056742315635440319850785955971778691217489549018252405663090942647336851233090216627626844042288232218750313675515156356371615736416096625775757829421781915838647005635439266387391508367303261294304643945388461401661479165782269529953421518649402372884838803183270037053775024206592826045713022864875766468841668674600805490996462164428489031500408989776416138003859107181116052026840973526240462014919953779477548608784263064678768827072688955402865031976494111458985986129388002727108770055626685538114124822241832253475369427781316403487024550934029430660994223746552792989871010139767583469745298940249670015676905218628127347557177099377071380763711068811749975721239845010350075092721239758636465558390814672509601491164960417825280093549364836792472642143752583818001428778031216689012928616479270777975094366170117038587079335352167463524854891445150627602110052880922510534238794042642919141324820344292731112461075554743852925740891960099995280464582250520476242444617226671206774213925688296245355946487421179444616821139164930261509040667404560804335537748459690115424528356120223345941112222276379459321610217378676703298155767734313543033875473855614474573369404952189314285154604849845007906267367764420068255404753482347160769801420874551192846806868009529085108426255272936627179262544528362352150571941434321145275813740040270030775581340218621769587797430385727951829758141954008923825390799592636642527634239557520113510846575889478102858658991887573391890419820025081223694593723550166320080571779475655803178681529181249551565278974305991618334787133306892660442175993743977463029444931460504613617509429805011882985077128325146582953968871239704595277350022198188482768548148343426384659128831416279623091401647358872262329778237341508389194973965308537618547925496652999023690789001399908410885563111820701940401343451812007226779859805217585155860764091478324226044315024905332466706232969791645710883849435213509411916972936445106387497599274861076352393509747517932989617074239110243763075666067850601443887738175375207003823272187591485589190658978510735827052975285208849503032281431594054773310471254425194121218718958329685246361751294127200378233195427446315772151627677371871569114107257948662592146490583647421006673990796228918364766525245037768806747791437137007417483467500011896795546977615507664300679232 7 64 ((t.val * 14 + j.val) * 6 + f)

def fk1 (t j : Fin 14) : Fin 14 := ⟨(fd t j 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 14) : Fin 14 := ⟨(fd t j 1).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 14) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 12) (t j : Fin 14) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 14) : Bool :=
  (List.finRange 14).all fun j => !nonadj t j || (farXY t j && (List.finRange 12).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 12) (t j : Fin 14) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) t) (hF : R0c s < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) t + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 t j) t (fk2 t j) t t j t 0 0 1 (R0c s + 1) (fd t j 2) (fd t j 3) (fd t j 5) (fd t j 4)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

/-- Certificates of the side facts, the same for every class: for a facet t, entry i of t, for the
slots (0, 2), (0, 3), (1, 2), (1, 3), has fields k, mk, mL, mR, m0 for the facts pot k ≤ pot t,
pot t ≤ pot (left slot) + 1, pot t ≤ pot (right slot) + 1 and R0c s + 1 ≤ pot t. -/
def sd (t : Fin 14) (i f : ℕ) : ℤ := tget 27302482936694811924843156683771297352639317302937978079854534533599025030744452270493948602536032624455048129739306025359936136857218687132709879917121619946724375025759494148892523960778886662741329895069936217760750092533192399163030867615454177637993724581892564480684647870967544927680899804707229504566708325492519671091724651377652632842533381691888002240160004456784477733843318797797239846971006734475156339508006547751475239756193769937640367913078892128632349369744128045985431998277386467715104 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 14) (i : ℕ) : Fin 14 := ⟨(sd t i 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 12) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 12).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 14).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 12) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 14 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 4603207540195804854462059444895218131431475318512451387392 4 p

def tgtv (p : ℕ) : ℕ := tgetN 4130684432183564487773554337376206654917469186759464102257 4 p

def tgtF (p : ℕ) : Fin 12 := ⟨tgtv p % 12, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 3740106076523478131741010824805278761368012082884410706039 4 8 p

def dyv (p : ℕ) : ℤ := tget 3349320087752804707475068522908349083503348353774750562184 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 14) : ℕ := tgetN 68809805717653313334757758321734402158950444894440583106946164762923582868210955408485594088748736904392384425635286938112719622683846438354147416250864136390203674286290145513880800251149805264151809998256562003453597305769486734754368343851699546068790204682039515389074330820731971561557403428001639924205924494058395608696762809307763857260474429103117983358594007220062611280550122751176381832093444158099482105280668271201443568297189674545080942240000517789740633480865243252341837705996132551587131612634819430196245368361559997128891063407819703589566438589666100266313544113924829965877057484560262466519705409509508237694753401865745432149810442077516028588062530672496683063090159899809972322734076451494289435443577969151505448337134828114330937054316658737833165084250219356534787123939571627896 4 (p * 14 + j.val)

def dlv (p : ℕ) (j : Fin 14) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 12 × Fin 12 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 14).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

/-- The edge tables agree with E. -/
def dlOK : Bool := dlOKl E 0

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- The pattern (c0, c1, c2, c3) of slack classes of the slots of t can occur beyond R0c: unused
slots have class 0, and a facet has no slot on each side of class at most 1. -/
def padOK (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 14) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 14) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 32 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (6), k1, k2, k3 (2 each), m1, m2, m3
(5 each, stored as value + 16), l0 (3). -/
def ruleT : ℕ := 3403965229331144873966006450613009222543306672408814558629171117891884628764946768156813946373506544509965003578711752776120404479577711180609960470672506252973104914329617131542968262197398436825994898445498403701124646629667796386461112880787279512661816043829833369957988857248670151752882714785059017730245820596175236774669117493926935170313366716841629041549810880961623983509142137223485036561270227524112253289965153989523517710465730649681653788618589275593894984042335508465578536810163637409964524149706279662509979351262051565302637644372221071497470096692020908613408156982002100261157090722502496166944138013042411804335644198224832994607026144489934109088634805523694969402587795313049002448183156377298494759904796420682078362852531700211916161294786841432758295100679121110504438899112639646331282879329154046883069257838328038706491243322160877688560207896825171476392658546481883205850119945688602578062638962812901178429099879659449422162786346022921960325993590409064283838748917871797295518728330205913457204989222921625119137725334582578798072787494054283927104670727033684345303336809662173204798234148385071258690002539733312414965541628806224468987805184136378427331590513913438805839219056549954999803077934706279697761056599461784138769728787549577414641029714123238317950672782873789187405992603359531104285998820605787471753262201888493402307182940501054214479567498311238326800499454223951522807143247299044355854747150344188228099638058644606478987221539143788176095322976425689350697526839071893573560415814328024139973356892003913194258379732280934089165233669922397426478977835723646165973087817995092012906811562785922955756138648666267082051578656401359450966689445091893042476417805861106198225832348040196539426331156845892446943070628156683625885743599805629665358806734196678411049604186315164421312636382228927640230754900954855554132662685272051420826992662572037699878248547543245949996277451543621046313511737097077608706289706230719643781818702261514818116611213493617857960765399600704531408727645537878564890311669086770599280177989043094353165019890041804951621740343880142651950506080921052678109414614349206682515667063913839950236484245869969068920932178161782223362705813692768009287294519928031670740040923751031114989172211540559232736328535970383719972940531314125382132163278117786639980688624844323514292492869530498308299967534893581401475002273223290717217535833076881097772325608367031966991797202370876952901
def ruleV : ℕ := 637015001161600856293404902937710570436711122865282345153936069489013023057360031209216945662105002625177132844203787164346845514726623009464465722232626742579474065130581837363057766421847448442859685281947329687415676569570984295246781441810778274710727139159247342682804251922860541927865126210857337854497657756692199084942902038906072942566191137835957576794112

def rword (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 32 (tgetN ruleT 6 (Nat.add (Nat.mul s.val 114) (Nat.add (tgetN 261837562900792134591276451200 7 t.val) (tgetN 887482660822010038931184365948240235183206964813957890739314112865550593974687387372799091013836181270342156528471956643638981764900683178917600097774386885941584026983588494663547975988214293637005946194051326224906761536933958560787009651225340954012313767839645469918528182519778995499972300116196762080861772537186799641372052039229731148127585710743774494669724035028078274314383204562674346744317949237283311331954090258953217635027196285758846494527264199299184269152547964150219911028892671187162397736340955439118087869176043960094570520394053750579661865866387769943286193424271341761443363128426113003259485239253250411887594209513129564405239915229166319525845296484387443216115349988605888423492051604475003695319313705700205063502757612160051995951888182888426399046452734054952753447340974511930235336933133311964818599055678420454090823115085979853016537767003520581633057885112649037453778876021238752585641537274999446541406027811259409984219117913355180839756433604016007002328360358574508703211575167446174300547429308345067373725092276013687432286064274684220675017435779205523856155109740187462098970824151406351180334135980927295859695986564654153172522354086724738935843143189053443421448748461949411881242660964073288459999189205369606793407156587873857658813130211328 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 6

def rsl (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 8 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 14 (Nat.mul 5 i)) 5) 16

def rl0 (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 29 3)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 14) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 14) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 12) (t : Fin 14) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 48 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
    decide (0 ≤ rl0 s t c0 c1 c2 c3 ∧
      (rm s t c0 c1 c2 c3 0 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1) ∧ (rm s t c0 c1 c2 c3 1 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) ≤ 1) ∧
      (rm s t c0 c1 c2 c3 2 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) ≤ 1) ∧
      rm s t c0 c1 c2 c3 0 * dA t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dA t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dA t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Ac t = 0 ∧
      rm s t c0 c1 c2 c3 0 * dB t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dB t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dB t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Bc t = 0 ∧
      0 < rm s t c0 c1 c2 c3 0 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0)) +
        rm s t c0 c1 c2 c3 1 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 1)) +
        rm s t c0 c1 c2 c3 2 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 2)) + rl0 s t c0 c1 c2 c3 * (R0c s + 1 - Cc s t))

/-- Kind 2: the line of slot k1 has no lattice points. -/
def ok2 (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 14) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 12).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

/-- The side certificates and the edge tables. The kernel decisions are definitions, which the
elaborator checks one after another, and the large ones come in pieces (one per potential or class):
as theorems they run in parallel and their memory adds up. -/
def tables_ok_dec : PLift (sidesOK = true ∧ dlOK = true) := ⟨by
  decide +kernel⟩

theorem tables_ok : sidesOK = true ∧ dlOK = true := tables_ok_dec.down

def farsOK0_dec : PLift (farsOK 0 = true) := ⟨by
  decide +kernel⟩

def farsOK1_dec : PLift (farsOK 1 = true) := ⟨by
  decide +kernel⟩

def farsOK2_dec : PLift (farsOK 2 = true) := ⟨by
  decide +kernel⟩

def farsOK3_dec : PLift (farsOK 3 = true) := ⟨by
  decide +kernel⟩

def farsOK4_dec : PLift (farsOK 4 = true) := ⟨by
  decide +kernel⟩

def farsOK5_dec : PLift (farsOK 5 = true) := ⟨by
  decide +kernel⟩

def farsOK6_dec : PLift (farsOK 6 = true) := ⟨by
  decide +kernel⟩

def farsOK7_dec : PLift (farsOK 7 = true) := ⟨by
  decide +kernel⟩

def farsOK8_dec : PLift (farsOK 8 = true) := ⟨by
  decide +kernel⟩

def farsOK9_dec : PLift (farsOK 9 = true) := ⟨by
  decide +kernel⟩

def farsOK10_dec : PLift (farsOK 10 = true) := ⟨by
  decide +kernel⟩

def farsOK11_dec : PLift (farsOK 11 = true) := ⟨by
  decide +kernel⟩

def farsOK12_dec : PLift (farsOK 12 = true) := ⟨by
  decide +kernel⟩

def farsOK13_dec : PLift (farsOK 13 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 14) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down, farsOK10_dec.down, farsOK11_dec.down, farsOK12_dec.down, farsOK13_dec.down]

def rulesOK0_dec : PLift (rulesOK 0 = true) := ⟨by
  decide +kernel⟩

def rulesOK1_dec : PLift (rulesOK 1 = true) := ⟨by
  decide +kernel⟩

def rulesOK2_dec : PLift (rulesOK 2 = true) := ⟨by
  decide +kernel⟩

def rulesOK3_dec : PLift (rulesOK 3 = true) := ⟨by
  decide +kernel⟩

def rulesOK4_dec : PLift (rulesOK 4 = true) := ⟨by
  decide +kernel⟩

def rulesOK5_dec : PLift (rulesOK 5 = true) := ⟨by
  decide +kernel⟩

def rulesOK6_dec : PLift (rulesOK 6 = true) := ⟨by
  decide +kernel⟩

def rulesOK7_dec : PLift (rulesOK 7 = true) := ⟨by
  decide +kernel⟩

def rulesOK8_dec : PLift (rulesOK 8 = true) := ⟨by
  decide +kernel⟩

def rulesOK9_dec : PLift (rulesOK 9 = true) := ⟨by
  decide +kernel⟩

def rulesOK10_dec : PLift (rulesOK 10 = true) := ⟨by
  decide +kernel⟩

def rulesOK11_dec : PLift (rulesOK 11 = true) := ⟨by
  decide +kernel⟩

def rulesOK12_dec : PLift (rulesOK 12 = true) := ⟨by
  decide +kernel⟩

def rulesOK13_dec : PLift (rulesOK 13 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 14) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down, rulesOK10_dec.down, rulesOK11_dec.down, rulesOK12_dec.down, rulesOK13_dec.down]

theorem far_ok (s : Fin 12) (t j : Fin 14) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
    farXY t j = true ∧ farC s t j = true := by
  have h := farsOK_all t
  unfold farsOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn : nonadj t j = true := by simp [nonadj, hjt, hjn]
  have h' := h j
  rw [hn] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h'
  have h2 := h'.2 s
  rw [hrep] at h2
  exact ⟨h'.1, by simpa using h2⟩

theorem side_ok (s : Fin 12) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
    (hi : (kl = 0 ∧ kr = 2 ∧ i = 0) ∨ (kl = 0 ∧ kr = 3 ∧ i = 1) ∨ (kl = 1 ∧ kr = 2 ∧ i = 2) ∨
      (kl = 1 ∧ kr = 3 ∧ i = 3))
    (hl : real t kl = true) (hr : real t kr = true) : sideXY t kl kr i = true ∧ sideC s t kl kr i = true := by
  have h := tables_ok.1
  unfold sidesOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h' := h t
  rw [hsp] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : sideOK t kl kr i = true := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold sideOK at key
  rw [hl, hr] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at key
  have h2 := key.2 s
  rw [hrep] at h2
  exact ⟨key.1, by simpa using h2⟩

theorem rule_ok (s : Fin 12) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : adm t c0 c1 c2 c3 = true) : ruleOK s t c0 c1 c2 c3 = true := by
  have h := rulesOK_all t
  unfold rulesOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h c0 h0 c1 h1 c2 h2 c3 h3
  rw [ha] at h'
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h'
  have h4 := h' s
  rw [hrep] at h4
  simpa using h4

theorem dlOKl_spec : ∀ (l : List (Fin 12 × Fin 12 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
    ∀ i (hi : i < l.length), (srcv (p + i) = l[i].1.val ∧ tgtv (p + i) = l[i].2.1.val ∧ dxv (p + i) = l[i].2.2.1 ∧
      dyv (p + i) = l[i].2.2.2 ∧ (l[i].2.2.1 ≠ 0 ∨ l[i].2.2.2 ≠ 0 ∨ l[i].1 ≠ l[i].2.1)) ∧
      ∀ j, dlv (p + i) j = dl l[i] j ∧ dl l[i] j ≤ 1 ∧ -dl l[i] j ≤ 1
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: l, p, h, i, hi => by
    simp only [dlOKl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      have h4 := dlOKl_spec l (p + 1) h3 i (by simpa using hi)
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact h4

theorem E_len : E.length = 48 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 48) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
    e.2.2.1 = dxv p ∧ e.2.2.2 = dyv p ∧ ∀ j, dlv p j = dl e j := by
  have hp' : p < E.length := E_len ▸ hp
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5⟩ := dlOKl_spec E 0 tables_ok.2 p hp'
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  exact ⟨E[p], List.getElem_mem hp', h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).1⟩

theorem E_step : ∀ e ∈ E, ∀ j : Fin 14, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 12 × Fin 12 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

/-- Slot facts m * c ≤ m * slack for three slots and the bound R0c s + 1 ≤ pot t, with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas_slot (x y : ℤ) (s : Fin 12) (t : Fin 14) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
    (hl0 : 0 ≤ l0)
    (ha : m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t = 0)
    (hb : m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t = 0)
    (hc : 0 < m1 * (c1 - dC s t k1) + m2 * (c2 - dC s t k2) + m3 * (c3 - dC s t k3) + l0 * (R0c s + 1 - Cc s t))
    (h1 : m1 * c1 ≤ m1 * (pot (x, y, s) t - pot (x, y, s) (nb t k1)))
    (h2 : m2 * c2 ≤ m2 * (pot (x, y, s) t - pot (x, y, s) (nb t k2)))
    (h3 : m3 * c3 ≤ m3 * (pot (x, y, s) t - pot (x, y, s) (nb t k3)))
    (hF : R0c s < pot (x, y, s) t) : False := by
  have e0 := mul_le_mul_of_nonneg_left (show R0c s + 1 ≤ pot (x, y, s) t by omega) hl0
  have ha' : (m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t) * x = 0 := by rw [ha, zero_mul]
  have hb' : (m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t) * y = 0 := by rw [hb, zero_mul]
  simp only [pot, dA, dB, dC] at h1 h2 h3 e0 ha' hb' hc
  linarith

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = R0c s every vertex of class s has a neighbor where F is one less. -/
theorem far_step (s : Fin 12) (t : Fin 14) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) (hrep : repB s t = true) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p : ∀ k, 0 ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    have := le_F (x, y, s) (nb t k)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ k, c k = (scl (pot (x, y, s) t - pot (x, y, s) (nb t k))).val :=
    ⟨_, fun _ => rfl⟩
  have c3 : ∀ k, c k < 3 := fun k => by
    rw [hc k]
    exact (scl _).isLt
  have q : ∀ k, (c k : ℤ) ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    rw [hc k]
    exact scl_le _ (p k)
  have e : ∀ k, c k ≤ 1 → pot (x, y, s) t - pot (x, y, s) (nb t k) = c k := fun k hk => by
    rw [hc k] at hk ⊢
    exact scl_eq _ (p k) hk
  have hs : ∀ (m : ℤ) k, (m < 0 → c k ≤ 1) →
      m * (c k : ℤ) ≤ m * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := fun m k hk => by
    by_cases hm : m < 0
    · exact le_of_eq (by rw [e k (hk hm)])
    · exact mul_le_mul_of_nonneg_left (q k) (by omega)
  have hcv : ∀ k, cv (c 0) (c 1) (c 2) (c 3) k = c k := by
    intro k
    fin_cases k <;> rfl
  have hpad : padOK t (c 0) (c 1) (c 2) (c 3) = true := by
    have hk : ∀ k, real t k = true ∨ c k = 0 := fun k => by
      by_cases hr : real t k = true
      · exact Or.inl hr
      right
      simp only [real, decide_eq_true_eq, not_not] at hr
      rw [hc k, hr, sub_self]
      rfl
    simp only [padOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩
  have hadm : adm t (c 0) (c 1) (c 2) (c 3) = true := by
    unfold adm
    rw [hpad, Bool.true_and]
    cases hsp : facetB t
    · rfl
    cases hl : closeL t (c 0) (c 1)
    · rfl
    cases hr : closeR t (c 2) (c 3)
    · rfl
    exfalso
    simp only [closeL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [closeR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hl with ⟨hl, hl1⟩ | ⟨hl, hl1⟩ <;> rcases hr with ⟨hr, hr1⟩ | ⟨hr, hr1⟩
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 2 0 hrep hsp (Or.inl ⟨rfl, rfl, rfl⟩) hl hr
      exact side s t 0 2 0 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 3 1 hrep hsp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hl hr
      exact side s t 0 3 1 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 3 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 2 2 hrep hsp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 2 2 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 3 3 hrep hsp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 3 3 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 3 hr1; omega) h hF
  have hv := rule_ok s t (c 0) (c 1) (c 2) (c 3) hrep (c3 0) (c3 1) (c3 2) (c3 3) hadm
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2
  · -- an edge that descends
    simp only [ok0, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hv
    obtain ⟨hlen, hsrc, hdiN, hd0, hd1, hd2, hd3⟩ := hv
    have hdi : dlv (re s t (c 0) (c 1) (c 2) (c 3)) t ≤ -1 := by
      unfold dlv
      omega
    have hd' : ∀ k, dlvN (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) + 1 ≤ c k + 8 := by
      intro k
      fin_cases k
      exacts [hd0, hd1, hd2, hd3]
    have hdk : ∀ k, dlv (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) ≤ (c k : ℤ) - 1 := fun k => by
      have := hd' k
      unfold dlv
      omega
    obtain ⟨e, hmem, hs1, -, -, -, hdl⟩ := edge_of _ hlen
    rw [hdl] at hdi
    simp only [hdl] at hdk
    have hs' : e.1 = s := Fin.ext (hs1.trans hsrc)
    have ha := adj_of_mem e hmem x y
    rw [hs'] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs'] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hjt : j = t
    · subst hjt
      omega
    by_cases hjn : ∃ k, j = nb t k
    · obtain ⟨k, rfl⟩ := hjn
      have := hdk k
      have := q k
      omega
    push Not at hjn
    have hf := far_ok s t j hrep hjt hjn
    have := far s t j hf.1 hf.2 x y h hF
    omega
  · -- a Farkas certificate over the slot facts and the bound
    simp only [ok1, decide_eq_true_eq, hcv] at hv
    obtain ⟨hl0, hn1, hn2, hn3, ha, hb, hcc⟩ := hv
    exact (farkas_slot x y s t _ _ _ _ _ _ _ _ _ _ hl0 ha hb hcc (hs _ _ hn1) (hs _ _ hn2) (hs _ _ hn3)
      (h ▸ hF)).elim
  · -- a line without lattice points
    simp only [ok2, decide_eq_true_eq, hcv] at hv
    obtain ⟨hc1, ha, hb, hcc⟩ := hv
    have e1 := e _ hc1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hcc (by simp only [dA, dB, dC]; linear_combination e1)).elim

theorem far_step' (v : V) (t : Fin 14) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

/-- The symmetry maps the edge table onto itself, is an involution, permutes the potentials with F
invariant, keeps R0c, fixes v0, and every pair and class has its checked representative. -/
def sym_ok_dec : PLift ((∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + 1 * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + 1 * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * 1 = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0) := ⟨by
  decide +kernel⟩

theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + 1 * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + 1 * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * 1 = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0 := sym_ok_dec.down

theorem sig_sig (v : V) : sig (sig v) = v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨h1, h2, h3, -, -⟩ := sym_ok.2.1 s
  simp only [sig, Prod.mk.injEq]
  exact ⟨by linear_combination h2, by linear_combination h3, h1⟩

theorem sig_inj {u w : V} (h : sig u = sig w) : u = w := by
  rw [← sig_sig u, ← sig_sig w, h]

theorem sig_adj (u w : V) (h : G.Adj u w) : G.Adj (sig u) (sig w) := by
  rw [G, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h | h⟩ := h
  · refine ⟨fun e => hne (sig_inj e), Or.inl ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩
  · refine ⟨fun e => hne (sig_inj e), Or.inr ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩

theorem sig_pot (v : V) (t : Fin 14) : pot (sig v) (rhoP t) = pot v t := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨-, ha, hb⟩ := sym_ok.2.2.1 t
  obtain ⟨hc, -⟩ := sym_ok.2.2.2.1 s t
  simp only [pot, sig]
  linear_combination x * ha + y * hb + hc

theorem sig_F (v : V) : F (sig v) = F v := by
  apply le_antisymm
  · apply F_le_all
    intro t
    have h := sig_pot v (rhoP t)
    rw [(sym_ok.2.2.1 t).1] at h
    rw [h]
    exact le_F v (rhoP t)
  · apply F_le_all
    intro t
    rw [← sig_pot v t]
    exact le_F (sig v) (rhoP t)

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  rcases (sym_ok.2.2.2.1 s t).2 with hr | hr
  · exact far_step s t x y ht hF hr
  · obtain ⟨w, hw, he⟩ := far_step' (sig (x, y, s)) (rhoP t) (by rw [sig_F, sig_pot]; exact ht)
      (by rw [sig_F]; show R0c (piS s) < F (x, y, s); rw [(sym_ok.2.1 s).2.2.2.1]; exact hF) hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_F]
      rw [sig_F] at he
      exact he

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 12) (a1 a2 a3 : Fin 14) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

/-- The near box of class s: the cells |x| ≤ BXn s, |y| ≤ BYn s hold its vertices with F ≤ R0c s. -/
def BXn (s : Fin 12) : ℕ := tgetN 40495106414 3 s.val

def BYn (s : Fin 12) : ℕ := tgetN 39267972900 3 s.val

theorem nb_c0 : ∀ s : Fin 12, 0 < 1 * (Cc s 2 - (R0c s)) + 5 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 22 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 12, 0 < 1 * (Cc s 5 - (3)) + 2 * (Cc s 13 - (3)) + 0 * (Cc s 0 - (3)) + 4 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 12, 0 < 2 * (Cc s 5 - (R0c s)) + 2 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 12, 0 < 5 * (Cc s 5 - (3)) + 2 * (Cc s 9 - (3)) + 0 * (Cc s 0 - (3)) + 24 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 12, 0 < 2 * (Cc s 2 - (R0c s)) + 2 * (Cc s 3 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 20 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 12, 0 < 4 * (Cc s 3 - (3)) + 2 * (Cc s 13 - (3)) + 0 * (Cc s 0 - (3)) + 18 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 12, 0 < 3 * (Cc s 9 - (R0c s)) + 2 * (Cc s 11 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 23 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 12, 0 < 4 * (Cc s 9 - (3)) + 2 * (Cc s 13 - (3)) + 0 * (Cc s 0 - (3)) + 22 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 12, 0 < 4 * (Cc s 5 - (-1)) + 4 * (Cc s 12 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 12) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 2 13 0 (R0c s) 1 5 0 (1) (0) ((BXn s : ℤ) + 1) 22 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 7 0 (R0c s) 2 2 0 (-1) (0) ((BXn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 3 0 (R0c s) 2 2 0 (0) (1) ((BYn s : ℤ) + 1) 20 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 11 0 (R0c s) 3 2 0 (0) (-1) ((BYn s : ℤ) + 1) 23 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 3 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 12) (hF : F (x, y, s) ≤ 3) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 5 13 0 (3) 1 2 0 (1) (0) (2) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 9 0 (3) 5 2 0 (-1) (0) (2) 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 13 0 (3) 4 2 0 (0) (1) (2) 18 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 13 0 (3) 4 2 0 (0) (-1) (2) 22 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 12 0 (-1) 4 4 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 1), 0),
    ((0, 0, 2), 1)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 12) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
  unfold fv
  rw [if_neg h]

theorem fv_of (v : V) (h : ∀ o ∈ O, o.1 ≠ v) : fv v = F v := by
  have hn : O.find? (fun o => decide (o.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simpa using h o ho
  unfold fv
  split_ifs
  · simp [hn]
  · rfl

/-- The vertex o of O has F and fv below 3 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 3 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 3) && E.all fun e =>
    (!decide (e.1 = o.1.2.2) || decide (fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1)) &&
    (!decide (e.2.1 = o.1.2.2) || decide (fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1))

/-- The check of entry k of O, one definition per entry. -/
def Ook (k : ℕ) : Bool := OokB (O.getD k ((0, 0, 0), 0))

def Ook0_dec : PLift (Ook 0 = true) := ⟨by
  decide +kernel⟩

def Ook1_dec : PLift (Ook 1 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 2) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down]

theorem O_len : O.length = 2 := by
  decide +kernel

/-- The vertices of O have F and fv below 3 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 3 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 3 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := Ook_all ⟨i, O_len ▸ hi⟩
  change Ook i = true at h
  unfold Ook OokB at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun e he => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact (h4 e he).1.resolve_left (not_not.2 hc)
  · exact (h4 e he).2.resolve_left (not_not.2 hc)

theorem adj_cases (u w : V) (h : G.Adj u w) : ∃ e ∈ E,
    (e.1 = u.2.2 ∧ w = (u.1 + e.2.2.1, u.2.1 + e.2.2.2, e.2.1)) ∨
    (e.2.1 = u.2.2 ∧ w = (u.1 - e.2.2.1, u.2.1 - e.2.2.2, e.1)) := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨x, y, s⟩ := u
  obtain ⟨x', y', s'⟩ := w
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · simp only at h1 h2 h3 h4
    exact ⟨e, he, Or.inl ⟨h1.symm, by rw [h2, h3, h4]⟩⟩
  · simp only at h1 h2 h3 h4
    refine ⟨e, he, Or.inr ⟨h2.symm, ?_⟩⟩
    rw [h1, h3, h4]
    simp

theorem lip_fv (u w : V) (h : G.Adj u w) : fv w ≤ fv u + 1 := by
  by_cases hu : ∃ o ∈ O, o.1 = u
  · obtain ⟨o, ho, rfl⟩ := hu
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := adj_cases o.1 w h
    · exact ((hO e he).1 h1).1
    · exact ((hO e he).2 h1).1
  by_cases hw : ∃ o ∈ O, o.1 = w
  · obtain ⟨o, ho, rfl⟩ := hw
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_cases o.1 u h.symm
    · rw [h2]
      exact ((hO e he).1 h1).2
    · rw [h2]
      exact ((hO e he).2 h1).2
  push Not at hu hw
  rw [fv_of u hu, fv_of w hw]
  exact lip u w h

theorem fv_nonneg (v : V) : 0 ≤ fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (O_ok o ho).2.1
  push Not at hv
  rw [fv_of v hv]
  exact F_nonneg v

def R0c_ge_dec : PLift (∀ s, 3 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 3 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 14) : ℕ := tgetN 328348672 3 i.val

def amN (i : Fin 14) : ℕ := tgetN 2501818450076 3 i.val

def bpN (i : Fin 14) : ℕ := tgetN 727665868800 3 i.val

def bmN (i : Fin 14) : ℕ := tgetN 84834 3 i.val

def kpN (s : Fin 12) (i : Fin 14) : ℕ := tgetN 606741748819223873215612477125103127897575850571372252666077388721036095535618978295625031362591070128030916179616767428505927116017049288609309791428226123851292858575690104039760467126516596364788146006000563100012727564553583702967646457985950301598289375952206351001494945881637583928165822491408804 6 (Nat.add (Nat.mul s.val 14) i.val)

def kmN (s : Fin 12) (i : Fin 14) : ℕ := tgetN 12000363644119115428829917793579346406741349257617020922113678992041530468406626310212105766986950688154714411388952035514672499625962075359704405655619188141912505323068028524090171820902171341404673443131370357700189780180699793295827643964599706768888341674056922130417095701929273552250507100160 6 (Nat.add (Nat.mul s.val 14) i.val)

def pqOK : Bool :=
  (List.finRange 14).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 12).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 12) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 12) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 12) (a b : ℕ) (i : Fin 14) :
    (potP s a b i : ℤ) - potQ s a b i = pot ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) i := by
  have h := pq_ok
  unfold pqOK at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, forall_const] at h
  obtain ⟨⟨hA, hB⟩, hK⟩ := h i
  have hK' := hK s
  simp only [potP, potQ, pot, Nat.add_eq, Nat.mul_eq]
  push_cast
  linear_combination (a : ℤ) * hA + (b : ℤ) * hB + hK'

/-- The larger of the differences p.1 - p.2 and q.1 - q.2, as a pair. -/
def pmax (p q : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)) q p

theorem pmax_val (p q : ℕ × ℕ) :
    ((pmax p q).1 : ℤ) - (pmax p q).2 = max ((p.1 : ℤ) - p.2) ((q.1 : ℤ) - q.2) := by
  unfold pmax
  cases h : Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)
  · have h' : ¬ Nat.add p.1 q.2 ≤ Nat.add q.1 p.2 := fun hc =>
      absurd (Nat.ble_eq_true_of_le hc) (by rw [h]; decide)
    simp only [cond_false, Nat.add_eq] at h' ⊢
    omega
  · have h' := Nat.le_of_ble_eq_true h
    simp only [cond_true, Nat.add_eq] at h' ⊢
    omega

/-- F at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there, as pairs. -/
def FP (s : Fin 12) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)) (potP s a b 12, potQ s a b 12)) (potP s a b 13, potQ s a b 13)

def FPn (s : Fin 12) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)) (Nat.add (potP s a b 12) (dlvN p 12), Nat.add (potQ s a b 12) 8)) (Nat.add (potP s a b 13) (dlvN p 13), Nat.add (potQ s a b 13) 8)

theorem FP_val (s : Fin 12) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 12) (a b p : ℕ) (hp : p < 48) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 12
    rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
  have key : ∀ i, ((Nat.add (potP s a b i) (dlvN p i) : ℕ) : ℤ) - (Nat.add (potQ s a b i) 8 : ℕ) =
      pot ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) i := by
    intro i
    have hsh := shift ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) e i
    rw [hs', ht', h3, h4] at hsh
    rw [hsh, ← potPQ_val, ← h5 i]
    simp only [dlv, Nat.add_eq]
    push_cast
    ring
  simp only [FPn, F, pmax_val, key]

/-- fv at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there: by the pairs off the cells of O. -/
def fvN (s : Fin 12) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 12) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 12) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 12) (a b p : ℕ) (hp : p < 48) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 19595533242633895961296652064741341261890786852826868776161330160719748571857658375167807822124697841919392286752568863251989568164749620257034891592353748048174210655782636357078420998731360184964218880
  | 1 => 362300392782951654914346963683541714534442904196595667599499740818420885507918943358215856945899212097023470085291956895975946109597901699140750492658412427900162678980608
  | 2 => 431175207035958732277724847136011248375233569935711659022366611581733219974269620785504630255061666302580959321742200651047811684176304023802906071660060086286973700931584
  | 3 => 23932765565951220364878619965706421432632764246941894568644135961523393489169200926521093016096690278657687552
  | 4 => 521770935145335893085132797155674292104115046718549336525202923774945392620940274607638308509408950063464448
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 30191699398579304580219122927619375836545864042627388707047140774363927997891337439841841847788037718596633856482874248743069384065151070334511283096344848817290150412288
  | 9 => 0
  | 10 => 39626605460635337261537598842210160287982858131343983184758049122216122687377820902237838671477854885079768056136506522165996164032625231511533411112953950844084471988224
  | 11 => 0
  | _ => 0

def nearE (s : Fin 12) (a b : ℕ) : ℕ := tgetN (nearT s.val) 6 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 12) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 1) ||
      (Nat.blt (nearE s a b) 48 && Nat.beq (srcv (nearE s a b)) s.val &&
        decide (fvNn s a b (nearE s a b) + 1 = fvN s a b))

def nearOK0_dec : PLift (nearOK 0 = true) := ⟨by
  decide +kernel⟩

def nearOK1_dec : PLift (nearOK 1 = true) := ⟨by
  decide +kernel⟩

def nearOK2_dec : PLift (nearOK 2 = true) := ⟨by
  decide +kernel⟩

def nearOK3_dec : PLift (nearOK 3 = true) := ⟨by
  decide +kernel⟩

def nearOK4_dec : PLift (nearOK 4 = true) := ⟨by
  decide +kernel⟩

def nearOK5_dec : PLift (nearOK 5 = true) := ⟨by
  decide +kernel⟩

def nearOK6_dec : PLift (nearOK 6 = true) := ⟨by
  decide +kernel⟩

def nearOK7_dec : PLift (nearOK 7 = true) := ⟨by
  decide +kernel⟩

def nearOK8_dec : PLift (nearOK 8 = true) := ⟨by
  decide +kernel⟩

def nearOK9_dec : PLift (nearOK 9 = true) := ⟨by
  decide +kernel⟩

def nearOK10_dec : PLift (nearOK 10 = true) := ⟨by
  decide +kernel⟩

def nearOK11_dec : PLift (nearOK 11 = true) := ⟨by
  decide +kernel⟩

theorem nearOK_all (k : Fin 12) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down]

/-- Every vertex of a checked class s with F at most R0c s, other than v0, has a neighbor where fv is
one less. -/
theorem near_desc_rep (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) (hrep : repC v.2.2 = true) :
    ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  obtain ⟨x, y, s⟩ := v
  change F (x, y, s) ≤ R0c s at hF
  change repC s = true at hrep
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h1 := nearOK_all s
  unfold nearOK at h1
  rw [hrep] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h' := h1 (x + BXn s).toNat (by omega) (y + BYn s).toNat (by omega)
  have ex : (((x + BXn s).toNat : ℕ) : ℤ) - BXn s = x := by omega
  have ey : (((y + BYn s).toNat : ℕ) : ℤ) - BYn s = y := by omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq] at h'
  rcases h' with (h2 | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨hlt, hs⟩, hfe⟩
  · have hv' := FP_val s (x + BXn s).toNat (y + BYn s).toNat
    rw [ex, ey] at hv'
    have hr : R0c s = (R0N s : ℤ) := rfl
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 1 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 12
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

/-- The image of entry k of O under sig is in O, with the same fv; one definition per entry. -/
def symOk (k : ℕ) : Bool :=
  O.any (fun o' => decide (o'.1 = sig (O.getD k ((0, 0, 0), 0)).1)) &&
    decide (fv (sig (O.getD k ((0, 0, 0), 0)).1) = fv (O.getD k ((0, 0, 0), 0)).1)

def symOk0_dec : PLift (symOk 0 = true) := ⟨by
  decide +kernel⟩

def symOk1_dec : PLift (symOk 1 = true) := ⟨by
  decide +kernel⟩

theorem symOk_all (k : Fin 2) : symOk k = true := by
  fin_cases k
  exacts [symOk0_dec.down, symOk1_dec.down]

theorem sym_O : ∀ o ∈ O, (∃ o' ∈ O, o'.1 = sig o.1) ∧ fv (sig o.1) = fv o.1 := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := symOk_all ⟨i, O_len ▸ hi⟩
  change symOk i = true at h
  unfold symOk at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact h

theorem sig_fv (v : V) : fv (sig v) = fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (sym_O o ho).2
  push Not at hv
  have hs : ∀ o ∈ O, o.1 ≠ sig v := by
    intro o ho he
    obtain ⟨o', ho', he'⟩ := (sym_O o ho).1
    apply hv o' ho'
    rw [he', he, sig_sig]
  rw [fv_of _ hs, fv_of _ hv, sig_F]

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  rcases (sym_ok.2.1 v.2.2).2.2.2.2 with hr | hr
  · exact near_desc_rep v hF hv hr
  · have hu : F (sig v) ≤ R0c (sig v).2.2 := by
      rw [sig_F]
      show F v ≤ R0c (piS v.2.2)
      rw [(sym_ok.2.1 v.2.2).2.2.2.1]
      exact hF
    have huv : sig v ≠ v0 := fun h => hv (by rw [← sig_sig v, h, sym_ok.2.2.2.2])
    obtain ⟨w, hw, he⟩ := near_desc_rep (sig v) hu huv hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_fv]
      rw [sig_fv] at he
      exact he

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  by_cases hF : F v ≤ R0c v.2.2
  · exact near_desc v hF hv
  have hge := R0c_ge v.2.2
  have hvO : ∀ o ∈ O, o.1 ≠ v := fun o ho he => by
    have := (O_ok o ho).1
    rw [he] at this
    omega
  obtain ⟨w, hw, he⟩ := far_desc v (by omega)
  have hwO : ∀ o ∈ O, o.1 ≠ w := fun o ho hw' => by
    have := (O_ok o ho).1
    rw [hw'] at this
    omega
  exact ⟨w, hw, by rw [fv_of v hvO, fv_of w hwO]; exact he⟩

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is fv: the value listed in O, and the largest potential off O. -/
theorem dist_eq (v : V) : G.dist v0 v = (fv v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (fv v).toNat)
  · show (fv v0).toNat = 0
    decide +kernel
  · intro u w h
    have := lip_fv u w h
    have := fv_nonneg w
    have := fv_nonneg u
    show (fv w).toNat ≤ (fv u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := fv_nonneg w
    show (fv w).toNat + 1 = (fv v).toNat
    omega

/-- Off the list O the graph distance from v0 is the largest potential. -/
theorem dist_eq_F (v : V) (hv : ∀ o ∈ O, o.1 ≠ v) : G.dist v0 v = (F v).toNat := by
  rw [dist_eq v, fv_of v hv]

/-- From n = 3 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 3 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
  unfold a
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [dist_eq v]
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := O_ok o ho
    omega
  push Not at hv
  rw [fv_of v hv]

/-- The cells |x| ≤ 1, |y| ≤ 1 of class s. -/
def boxS (s : Fin 12) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 12) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 3) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 3 := by
    by_cases hv : ∃ o ∈ O, o.1 = (x, y, s)
    · obtain ⟨o, ho, he⟩ := hv
      have := (O_ok o ho).1
      rw [he] at this
      omega
    push Not at hv
    rw [fv_of _ hv] at h
    have := F_nonneg (x, y, s)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := small_box x y s hb
  rw [boxS, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 3, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 3) : a n = ∑ s : Fin 12, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 12)) : Set (Fin 12)).PairwiseDisjoint
      fun s => (boxS s).filter fun v => (fv v).toNat = n := by
    intro s _ t _ hst
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hst ((boxS_cls s v (Finset.mem_filter.1 hv).1).symm.trans (boxS_cls t v (Finset.mem_filter.1 hv').1))
  rw [← Finset.card_biUnion hd]
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, dist_eq v]
  constructor
  · intro h
    exact ⟨v.2.2, Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_boxS v (by omega), h⟩⟩
  · rintro ⟨s, -, hs⟩
    exact (Finset.mem_filter.1 hs).2

/-- The number of vertices of class s at distance n, for n < 3. -/
def smallT (s : Fin 12) (n : ℕ) : ℕ := tgetN 39263930506 1 (Nat.add (Nat.mul s.val 3) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 12) : Bool :=
  (List.range 3).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

def smallOK0_dec : PLift (smallOK 0 = true) := ⟨by
  decide +kernel⟩

def smallOK1_dec : PLift (smallOK 1 = true) := ⟨by
  decide +kernel⟩

def smallOK2_dec : PLift (smallOK 2 = true) := ⟨by
  decide +kernel⟩

def smallOK3_dec : PLift (smallOK 3 = true) := ⟨by
  decide +kernel⟩

def smallOK4_dec : PLift (smallOK 4 = true) := ⟨by
  decide +kernel⟩

def smallOK5_dec : PLift (smallOK 5 = true) := ⟨by
  decide +kernel⟩

def smallOK6_dec : PLift (smallOK 6 = true) := ⟨by
  decide +kernel⟩

def smallOK7_dec : PLift (smallOK 7 = true) := ⟨by
  decide +kernel⟩

def smallOK8_dec : PLift (smallOK 8 = true) := ⟨by
  decide +kernel⟩

def smallOK9_dec : PLift (smallOK 9 = true) := ⟨by
  decide +kernel⟩

def smallOK10_dec : PLift (smallOK 10 = true) := ⟨by
  decide +kernel⟩

def smallOK11_dec : PLift (smallOK 11 = true) := ⟨by
  decide +kernel⟩

theorem smallOK_all (k : Fin 12) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down, smallOK10_dec.down, smallOK11_dec.down]

/-- The coordination sequence below n = 3. -/
theorem small_vals : (List.range 3).map a = [1, 3, 6] := by
  have hc : ∀ n ∈ List.range 3, a n = ∑ s : Fin 12, smallT s n := by
    intro n hn
    rw [List.mem_range] at hn
    rw [a_small n (by omega)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have h := smallOK_all s
    unfold smallOK at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h n (List.mem_range.2 hn))
  rw [List.map_congr_left hc]
  decide +kernel


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 12 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 140 moves every quotient by an integer (`inner_shift`,
`S_shift`). The kernel checks run over natural numbers in loops by the recursor of ℕ (`allR`,
`sumR`, `maxR`), on tables packed into natural numbers (`ctabN`). The section lives in the namespace
`Count`; `gf`, `recur`, `controls`, `a_step` and `a_closed` are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T. -/
def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- f 0 && ... && f (n - 1), by the recursor of ℕ: the kernel's cheapest loop. -/
noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- f 0 + ... + f (n - 1), by the recursor of ℕ. -/
noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

/-- The largest of f 0, ..., f (n - 1), and 0 for n = 0, by the recursor of ℕ. -/
noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

/-- f a && ... && f (a + w - 1): one piece of a kernel check. -/
noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

/-- The potential tables of the distance part as natural numbers. -/
def AW (i : ℕ) : ℕ := tgetN 19235594291619412 4 i

def BW (i : ℕ) : ℕ := tgetN 43573494031856454 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 14) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 14) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 12) (i : Fin 14) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 106273110 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 14) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 583185295958546 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 4

def Ap (i : Fin 14) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 28880499980173332 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 14) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 1267036918042 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 2

def al (i : Fin 14) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 178954240 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 14) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 14, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 14, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 14) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 14) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 14, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 14, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 12) (i : Fin 14) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 12) (i j : Fin 14) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 14) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 14) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 12) (i : Fin 14) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem F_attained (v : V) : ∃ k : Fin 14, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 14 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 14) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem piece_iff (v : V) (i : Fin 14) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 13) 14

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 14

def ehV (k : ℕ) : ℕ := ctabN 16382 1 k

def ekV (k : ℕ) : ℕ := ctabN 8192 1 k

def fin_prevK : PLift (∀ i : Fin 14, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 14, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 14, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 14, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (12 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 4145290139189373158910266738996636037932420224741135030846285163272510323361600328504424481119215571522278514000739431963697904351652912436436722051235679547497623533115935885273280727279451405161355972345931954109631328578178557191731369275046832033173110658050202253689821082026389608136704 5 k

def cf2V (k : ℕ) : ℕ := ctabN 336701414610174475292437998478438200306435797965948742621312194128043857481704736294209479473094389317573338689872440377107077570575099030666918984454753639989096118605146332342508197540560521615125041949934174827280843334493188903596463066989869735904767208238211602536440167546880 5 k

def cf3V (k : ℕ) : ℕ := ctabN 102684921533986306345009691355377627060604758431500499695171368651717339788967913495496446600273233511158785400537289575791859478421223317465857157409218401479740098924843856536325951005522257491768769893371262335290871062239462509056 4 k

def cf0V (k : ℕ) : ℕ := ctabN 2346883248327541507833569897153335146281671583106753317098246948456515400484795300213640025350963834422477757379218147305099386193560675714610263753501937109845969159569323584 3 k

def cf1 (i j : Fin 14) : ℤ := (cf1V (j.val + 14 * i.val) : ℤ)

def cf2 (i j : Fin 14) : ℤ := (cf2V (j.val + 14 * i.val) : ℤ)

def cf3 (i j : Fin 14) : ℤ := (cf3V (j.val + 14 * i.val) : ℤ)

def cf0 (i j : Fin 14) : ℤ := (cf0V (j.val + 14 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 12) (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (12 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 20))

def certGK : PLift ((allR 14 fun i => allR 14 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 14 fun i => allR 14 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 7 5 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 12) : certS s = true := by
  rcases (show s < 7 ∨ 7 ≤ s by omega) with h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

/-- The gradient parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certG_ok (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certC_ok (s : Fin 12) (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 14) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 12) (i : Fin 14) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 12) (i : Fin 14) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 12) (i j : Fin 14) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 12) (i : Fin 14) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 12) (i : Fin 14) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 12) (i j : Fin 14) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 12) (i : Fin 14) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 12) (i : Fin 14) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 14) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 14) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 12) (i : Fin 14) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 12 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 12) (i : Fin 14) (n u : ℤ) (hn : 12 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 12 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-5, 5]: a natural-number check. -/
def cbK : PLift ((allR 12 fun s => allR 14 fun i => Nat.ble (CW s i) 13 && Nat.ble 8 (Nat.add (CW s i) 5)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 12) (j : Fin 14) : -5 ≤ Cc s j ∧ Cc s j ≤ 5 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 5)) (1 * n + 5) ×ˢ
    (Finset.Icc (-(1 * n + 5)) (1 * n + 5) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 2 * Ac 6 = 12 ∧ 1 * Bc 5 + 2 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 12 = (-8) ∧ 1 * Bc 0 + 1 * Bc 12 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 10 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-10)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 2 * Ac 6 = 12 ∧ 1 * Bc 5 + 2 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 12 = (-8) ∧ 1 * Bc 0 + 1 * Bc 12 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 10 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-10) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 12) :
    12 * x ≤ 3 * F (x, y, s) + 15 ∧
    8 * (-x) ≤ 2 * F (x, y, s) + 10 ∧
    10 * y ≤ 2 * F (x, y, s) + 10 ∧
    10 * (-y) ≤ 2 * F (x, y, s) + 10 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 2 * pot (x, y, s) 6 =
      12 * x + 1 * Cc s 5 + 2 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 12 =
      8 * (-x) + 1 * Cc s 0 + 1 * Cc s 12 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 12
  have k1 := Cbound s 0
  have l1 := Cbound s 12
  have e2 : 1 * pot (x, y, s) 9 + 1 * pot (x, y, s) 10 =
      10 * y + 1 * Cc s 9 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 9
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 9
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 2 + 1 * pot (x, y, s) 3 =
      10 * (-y) + 1 * Cc s 2 + 1 * Cc s 3 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 2
  have r3 := le_F (x, y, s) 3
  have k3 := Cbound s 2
  have l3 := Cbound s 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 12) (i : Fin 14) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 12) (i : Fin 14) (n : ℤ) (hn : 12 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def inner (s : Fin 12) (i : Fin 14) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 12) (i : Fin 14) (n : ℤ) (hn : 12 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 12 × Fin 14, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 12 × Fin 14, inner p.1 p.2 n

/-! Shifting n by 140 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 2845126813701941032629587713756230 8 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 14) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 52537499345836984799615332699 7 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 56

def mh (i : Fin 14) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 227080229434385172152679663644 7 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 56

def mk (i : Fin 14) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 14, (140 : ℤ) = gc i * Lq i ∧ 140 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 140 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 14, (140 : ℤ) = gc i * Lq i ∧ 140 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 140 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 12) (i : Fin 14) (n : ℤ) :
    inner s i (n + 140) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 140 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 140 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 140) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 140) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 140) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 12 × Fin 14, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 140) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 140 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 140 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 12 + r with r < 140: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 1011775 2 k

def uhMV (k : ℕ) : ℕ := ctabN 5110530048163840 4 k

def ukPV (k : ℕ) : ℕ := ctabN 233836480 2 k

def ukMV (k : ℕ) : ℕ := ctabN 558899398690 4 k

def dhV (k : ℕ) : ℕ := ctabN 153613537057481301318 5 k

def dkV (k : ℕ) : ℕ := ctabN 445396581608109363429 5 k

def mhkV (k : ℕ) : ℕ := ctabN 503096518935 3 k

def uh (i : Fin 14) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 14) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 14) : ℤ := dhV i.val

def dk (i : Fin 14) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 2951592841001862270791347625146112917552830091296 1 (Nat.add i (Nat.mul 14 s))

def QQ (s i : ℕ) : ℕ := ctabN 2328989579486706256311231074075325574075853871815556768708806977476803780219046471774335762869321006912746774509146648946700214105746359193608200657082869788506525376457330356167018050408943244752044470206775622021680029624015067248859206944446742963460 5 (Nat.add i (Nat.mul 14 s))

def AH (s i : ℕ) : ℕ := ctabN 44891565499657482575237426240623193261615413583713364565570216626059902316902662581811836299931656245629963805590780899142310751335124228552290985104041259698953822155938729789216873094649342881466497723616351581127773616848076040120138057345249674092712552439866861707885585712309103315638245101770188 6 (Nat.add i (Nat.mul 14 s))

def AK (s i : ℕ) : ℕ := ctabN 1375176907149999155002108390691286936209638395019156095626747883865780953735046344859211851680338278258927463835802381174106498134723087516888513965563822421637169560603652825520260882113615071583688287534788485988617137681468096740422143093336414325261176964842125372154203730714009446517969197369180546 6 (Nat.add i (Nat.mul 14 s))

def WH (s i : ℕ) : ℕ := ctabN 306646340788231719844554974300271503554014184575034252192799698318757691761350237514670954776466946289256730874045005420120054176886022831040486857538140962344262928407141811813261195579977708939229793725629263699218946189150082162523393155863105330086203114322775502286022170515268209667644669016481113856798474038582428778308785744587552467289882230784 7 (Nat.add i (Nat.mul 14 s))

def WK (s i : ℕ) : ℕ := ctabN 155016663463433808803690231756619572712384746066469795439876906429420780427682621514730609010138553762161273057637641869999625265854241738827046650498291812108666238506525225650460688503849733156221192971917721390055865796797411945554305455377275569108602838497534065282871463002767406539192126174 6 (Nat.add i (Nat.mul 14 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 12 fun s => allR 14 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 20 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 12) (i : Fin 14) :
    PP s.val i.val < gcV i.val ∧
    (12 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

/-- Piece (s, i) at n = 12 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 12 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 12) (i : Fin 14) (r : ℕ) :
    ((12 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (12 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 12) (i : Fin 14) (r : ℕ) (hr : r < 140) :
    inner s i ((12 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (140 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 140 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((12 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (12 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((12 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((12 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 17714890783376995995022908448810999195108430809250987966375165188276306851124072199534366501025966294500064498853411514195895358155564086070916601028699401840140546348114478294807671501942323281632177034776491862827205160701931269857831759485680890663841050074112212215854764079013251719793176084926250531080000029430023901012497122116470444640696692407386694782077590151125766600 9 k

def tblV (k : ℕ) : ℕ := ctabN 18025298220372029670611405061018580274452925050404187682545981850839534916583611148327413426917387224178304186868054639619679700283266095147682471599386263592517980968033286233366686745904660534872712557213205694737660958816570514830353543580210565586376545067929167359719099855316432002897672559357056740587641256109453731897590157899871125288401651918915450866558736735991241226 9 k

def initV (k : ℕ) : ℕ := ctabN 409 3 k

/-- The step of the closed form at residue t mod 140. -/
def dv (t : ℕ) : ℕ := dtabV (t % 140)

/-- The sequence in closed form: b(n + 140) = b(n) + dv (n - 3) for n ≥ 3. -/
def b (n : ℕ) : ℕ :=
  if n < 3 then initV n else dv (n - 3) * ((n - 3) / 140) + tblV ((n - 3) % 140)

theorem b_step (n : ℕ) (hn : 3 ≤ n) : b (n + 140) = b n + dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 140 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 140 - 3 = n - 3 + 140 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 140)]
  ring

theorem b_shift (n : ℕ) (hn : 3 ≤ n) : b (n + 140) = b n + 1 * dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 140 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 140 - 3 = n - 3 + 140 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 140)]
  ring

/-- b on the residue class of 3 + j mod 140. -/
theorem b_res (k j : ℕ) (hj : j < 140) : b (140 * k + (3 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (140 * k + (3 + j) < 3) by omega),
    show 140 * k + (3 + j) - 3 = j + 140 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 140), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 12 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 140 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 12 fun s => allR 14 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 12 fun s => sumR 14 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 12 r)) &&
    Nat.beq (sumR 12 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 9 r)))

/-! The window n = 12, ..., 151, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 8 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 16 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 24 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 32 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 40 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 48 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 56 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 64 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 72 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 80 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 88 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 96 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 104 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 112 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 120 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 128 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 136 4 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 140) :
    (∀ s, s < 12 → ∀ i, i < 14 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 12 fun s => sumR 14 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (12 + r) ∧
    (sumR 12 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (9 + r) := by
  have h : periodR r = true := by
    rcases (show r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 88) ∨ (88 ≤ r ∧ r < 96) ∨ (96 ≤ r ∧ r < 104) ∨ (104 ≤ r ∧ r < 112) ∨ (112 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 128) ∨ (128 ≤ r ∧ r < 136) ∨ 136 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK8.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK9.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK10.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK11.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK12.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK13.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK14.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK15.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK16.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK17.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 12) (hi : i < 14) (hr : r < 140) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 12 fun s => sumR 14 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 12 × Fin 14, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 14 fun i => f s i : ℕ) : ℤ)) 12]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 14]

theorem S_window (r : ℕ) (hr : r < 140) : S ((12 : ℤ) + r) = b (12 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 140) : Gs ((12 : ℤ) + r) = ((1 * dv (9 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

/-- Every piece length is nonnegative from n = 12 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 12) (i : Fin 14) (n : ℤ) (hn : 12 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 12 + t := ⟨(n - 12).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 140
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 140) (by omega) (by omega)
      have e : (12 : ℤ) + t = (12 + (t - 140 : ℕ)) + 140 := by
        push_cast [Nat.cast_sub (by omega : 140 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 12 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 140 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 12 ≤ n) : (1 : ℤ) * (dv (n - 3) : ℤ) = Gs n := by
  have hr : (n - 12) % 140 < 140 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((12 : ℤ) + (((n - 12) % 140 : ℕ) : ℤ)) + 140 * (((n - 12) / 140 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 3) = dv (9 + (n - 12) % 140) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 12 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 152
    · obtain ⟨r, rfl⟩ : ∃ r, n = 12 + r := ⟨n - 12, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 140) (by omega) (by omega)
      have h2 := S_shift ((n - 140 : ℕ) : ℤ)
      have h3 := b_shift (n - 140) (by omega)
      have h4 := grow (n - 140) (by omega)
      rw [show n - 140 + 140 = n by omega] at h3
      rw [show ((n - 140 : ℕ) : ℤ) + 140 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 11 lie in the box -4 ≤ x ≤ 4, -3 ≤ y ≤ 3 (`small_box`). In natural-number
coordinates a = x + 4, b = y + 3 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 12) (h : F (x, y, s) ≤ 11) :
    -4 ≤ x ∧ x ≤ 4 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 4, (b : ℤ) - 3, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 56) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 4) (Nat.mul (BW i) 3)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 12) (i : Fin 14) :
    pot ((a : ℤ) - 4, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 14 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 12) : F ((a : ℤ) - 4, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 4, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 4, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 14 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 14 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 4, (b : ℤ) - 3, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 4, (b : ℤ) - 3, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 4, (b : ℤ) - 3, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 9 fun a => sumR 7 fun b => sumR 12 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 3 .. 11, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 3 9 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 12) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 12) : V := ((q.1 : ℤ) - 4, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 11) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 9 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 12 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 4).toNat, (y + 3).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 4).toNat (y + 3).toNat s
        rw [show (((x + 4).toNat : ℕ) : ℤ) - 4 = x by omega,
          show (((y + 3).toNat : ℕ) : ℤ) - 3 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 12]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 3 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 3. The terms from 3 to 11 are counted in the box, those from 12 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 140, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 3 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 12 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 3).map b = [1, 3, 6]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 3) : a n = b n := by
  have h : (List.range 3).map a = (List.range 3).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 3 ∨ (3 ≤ n ∧ n < 12) ∨ 12 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 140 → dtabV r = 456) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 140 → dtabV r = 456 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 456 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 140) = a(n) + 456 for n ≥ 3. -/
theorem a_step (n : ℕ) (hn : 3 ≤ n) : a (n + 140) = a n + 456 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 456 ∧ tblV 0 = 10 ∧ dv 1 = 456 ∧ tblV 1 = 13 ∧ dv 2 = 456 ∧ tblV 2 = 16 ∧ dv 3 = 456 ∧ tblV 3 = 19 ∧ dv 4 = 456 ∧ tblV 4 = 20 ∧ dv 5 = 456 ∧ tblV 5 = 26 ∧ dv 6 = 456 ∧ tblV 6 = 35 ∧ dv 7 = 456 ∧ tblV 7 = 34) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 456 ∧ tblV 8 = 31 ∧ dv 9 = 456 ∧ tblV 9 = 34 ∧ dv 10 = 456 ∧ tblV 10 = 46 ∧ dv 11 = 456 ∧ tblV 11 = 51 ∧ dv 12 = 456 ∧ tblV 12 = 46 ∧ dv 13 = 456 ∧ tblV 13 = 49 ∧ dv 14 = 456 ∧ tblV 14 = 56 ∧ dv 15 = 456 ∧ tblV 15 = 62) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 456 ∧ tblV 16 = 61 ∧ dv 17 = 456 ∧ tblV 17 = 62 ∧ dv 18 = 456 ∧ tblV 18 = 69 ∧ dv 19 = 456 ∧ tblV 19 = 72 ∧ dv 20 = 456 ∧ tblV 20 = 76 ∧ dv 21 = 456 ∧ tblV 21 = 79 ∧ dv 22 = 456 ∧ tblV 22 = 82 ∧ dv 23 = 456 ∧ tblV 23 = 83) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 456 ∧ tblV 24 = 84 ∧ dv 25 = 456 ∧ tblV 25 = 92 ∧ dv 26 = 456 ∧ tblV 26 = 99 ∧ dv 27 = 456 ∧ tblV 27 = 100 ∧ dv 28 = 456 ∧ tblV 28 = 97 ∧ dv 29 = 456 ∧ tblV 29 = 100 ∧ dv 30 = 456 ∧ tblV 30 = 110 ∧ dv 31 = 456 ∧ tblV 31 = 115) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 456 ∧ tblV 32 = 112 ∧ dv 33 = 456 ∧ tblV 33 = 113 ∧ dv 34 = 456 ∧ tblV 34 = 122 ∧ dv 35 = 456 ∧ tblV 35 = 128 ∧ dv 36 = 456 ∧ tblV 36 = 127 ∧ dv 37 = 456 ∧ tblV 37 = 126 ∧ dv 38 = 456 ∧ tblV 38 = 133 ∧ dv 39 = 456 ∧ tblV 39 = 138) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 456 ∧ tblV 40 = 140 ∧ dv 41 = 456 ∧ tblV 41 = 145 ∧ dv 42 = 456 ∧ tblV 42 = 148 ∧ dv 43 = 456 ∧ tblV 43 = 149 ∧ dv 44 = 456 ∧ tblV 44 = 148 ∧ dv 45 = 456 ∧ tblV 45 = 156 ∧ dv 46 = 456 ∧ tblV 46 = 165 ∧ dv 47 = 456 ∧ tblV 47 = 164) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 456 ∧ tblV 48 = 163 ∧ dv 49 = 456 ∧ tblV 49 = 166 ∧ dv 50 = 456 ∧ tblV 50 = 176 ∧ dv 51 = 456 ∧ tblV 51 = 179 ∧ dv 52 = 456 ∧ tblV 52 = 176 ∧ dv 53 = 456 ∧ tblV 53 = 179 ∧ dv 54 = 456 ∧ tblV 54 = 186 ∧ dv 55 = 456 ∧ tblV 55 = 194) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 456 ∧ tblV 56 = 193 ∧ dv 57 = 456 ∧ tblV 57 = 192 ∧ dv 58 = 456 ∧ tblV 58 = 197 ∧ dv 59 = 456 ∧ tblV 59 = 202 ∧ dv 60 = 456 ∧ tblV 60 = 206 ∧ dv 61 = 456 ∧ tblV 61 = 209 ∧ dv 62 = 456 ∧ tblV 62 = 214 ∧ dv 63 = 456 ∧ tblV 63 = 215) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 456 ∧ tblV 64 = 214 ∧ dv 65 = 456 ∧ tblV 65 = 220 ∧ dv 66 = 456 ∧ tblV 66 = 229 ∧ dv 67 = 456 ∧ tblV 67 = 230 ∧ dv 68 = 456 ∧ tblV 68 = 227 ∧ dv 69 = 456 ∧ tblV 69 = 232 ∧ dv 70 = 456 ∧ tblV 70 = 242 ∧ dv 71 = 456 ∧ tblV 71 = 245) :=
  ⟨by decide +kernel⟩

def closedK9 : PLift (dv 72 = 456 ∧ tblV 72 = 240 ∧ dv 73 = 456 ∧ tblV 73 = 243 ∧ dv 74 = 456 ∧ tblV 74 = 252 ∧ dv 75 = 456 ∧ tblV 75 = 258 ∧ dv 76 = 456 ∧ tblV 76 = 259 ∧ dv 77 = 456 ∧ tblV 77 = 258 ∧ dv 78 = 456 ∧ tblV 78 = 263 ∧ dv 79 = 456 ∧ tblV 79 = 266) :=
  ⟨by decide +kernel⟩

def closedK10 : PLift (dv 80 = 456 ∧ tblV 80 = 270 ∧ dv 81 = 456 ∧ tblV 81 = 275 ∧ dv 82 = 456 ∧ tblV 82 = 278 ∧ dv 83 = 456 ∧ tblV 83 = 281 ∧ dv 84 = 456 ∧ tblV 84 = 280 ∧ dv 85 = 456 ∧ tblV 85 = 286 ∧ dv 86 = 456 ∧ tblV 86 = 293 ∧ dv 87 = 456 ∧ tblV 87 = 294) :=
  ⟨by decide +kernel⟩

def closedK11 : PLift (dv 88 = 456 ∧ tblV 88 = 293 ∧ dv 89 = 456 ∧ tblV 89 = 296 ∧ dv 90 = 456 ∧ tblV 90 = 308 ∧ dv 91 = 456 ∧ tblV 91 = 311 ∧ dv 92 = 456 ∧ tblV 92 = 306 ∧ dv 93 = 456 ∧ tblV 93 = 307 ∧ dv 94 = 456 ∧ tblV 94 = 316 ∧ dv 95 = 456 ∧ tblV 95 = 324) :=
  ⟨by decide +kernel⟩

def closedK12 : PLift (dv 96 = 456 ∧ tblV 96 = 323 ∧ dv 97 = 456 ∧ tblV 97 = 324 ∧ dv 98 = 456 ∧ tblV 98 = 329 ∧ dv 99 = 456 ∧ tblV 99 = 332 ∧ dv 100 = 456 ∧ tblV 100 = 334 ∧ dv 101 = 456 ∧ tblV 101 = 339 ∧ dv 102 = 456 ∧ tblV 102 = 344 ∧ dv 103 = 456 ∧ tblV 103 = 345) :=
  ⟨by decide +kernel⟩

def closedK13 : PLift (dv 104 = 456 ∧ tblV 104 = 346 ∧ dv 105 = 456 ∧ tblV 105 = 352 ∧ dv 106 = 456 ∧ tblV 106 = 359 ∧ dv 107 = 456 ∧ tblV 107 = 358 ∧ dv 108 = 456 ∧ tblV 108 = 357 ∧ dv 109 = 456 ∧ tblV 109 = 362 ∧ dv 110 = 456 ∧ tblV 110 = 372 ∧ dv 111 = 456 ∧ tblV 111 = 377) :=
  ⟨by decide +kernel⟩

def closedK14 : PLift (dv 112 = 456 ∧ tblV 112 = 372 ∧ dv 113 = 456 ∧ tblV 113 = 373 ∧ dv 114 = 456 ∧ tblV 114 = 380 ∧ dv 115 = 456 ∧ tblV 115 = 388 ∧ dv 116 = 456 ∧ tblV 116 = 389 ∧ dv 117 = 456 ∧ tblV 117 = 388 ∧ dv 118 = 456 ∧ tblV 118 = 395 ∧ dv 119 = 456 ∧ tblV 119 = 398) :=
  ⟨by decide +kernel⟩

def closedK15 : PLift (dv 120 = 456 ∧ tblV 120 = 400 ∧ dv 121 = 456 ∧ tblV 121 = 403 ∧ dv 122 = 456 ∧ tblV 122 = 408 ∧ dv 123 = 456 ∧ tblV 123 = 411 ∧ dv 124 = 456 ∧ tblV 124 = 410 ∧ dv 125 = 456 ∧ tblV 125 = 418 ∧ dv 126 = 456 ∧ tblV 126 = 425 ∧ dv 127 = 456 ∧ tblV 127 = 424) :=
  ⟨by decide +kernel⟩

def closedK16 : PLift (dv 128 = 456 ∧ tblV 128 = 421 ∧ dv 129 = 456 ∧ tblV 129 = 426 ∧ dv 130 = 456 ∧ tblV 130 = 438 ∧ dv 131 = 456 ∧ tblV 131 = 441 ∧ dv 132 = 456 ∧ tblV 132 = 438 ∧ dv 133 = 456 ∧ tblV 133 = 439 ∧ dv 134 = 456 ∧ tblV 134 = 446 ∧ dv 135 = 456 ∧ tblV 135 = 452) :=
  ⟨by decide +kernel⟩

def closedK17 : PLift (dv 136 = 456 ∧ tblV 136 = 453 ∧ dv 137 = 456 ∧ tblV 137 = 454 ∧ dv 138 = 456 ∧ tblV 138 = 459 ∧ dv 139 = 456 ∧ tblV 139 = 464) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (140 * k + 3) = 456 * k + 10 ∧
    a (140 * k + 4) = 456 * k + 13 ∧
    a (140 * k + 5) = 456 * k + 16 ∧
    a (140 * k + 6) = 456 * k + 19 ∧
    a (140 * k + 7) = 456 * k + 20 ∧
    a (140 * k + 8) = 456 * k + 26 ∧
    a (140 * k + 9) = 456 * k + 35 ∧
    a (140 * k + 10) = 456 * k + 34 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 3 = 140 * k + (3 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 140 * k + 4 = 140 * k + (3 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 140 * k + 5 = 140 * k + (3 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 140 * k + 6 = 140 * k + (3 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 140 * k + 7 = 140 * k + (3 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 140 * k + 8 = 140 * k + (3 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 140 * k + 9 = 140 * k + (3 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 140 * k + 10 = 140 * k + (3 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (140 * k + 11) = 456 * k + 31 ∧
    a (140 * k + 12) = 456 * k + 34 ∧
    a (140 * k + 13) = 456 * k + 46 ∧
    a (140 * k + 14) = 456 * k + 51 ∧
    a (140 * k + 15) = 456 * k + 46 ∧
    a (140 * k + 16) = 456 * k + 49 ∧
    a (140 * k + 17) = 456 * k + 56 ∧
    a (140 * k + 18) = 456 * k + 62 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 11 = 140 * k + (3 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 140 * k + 12 = 140 * k + (3 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 140 * k + 13 = 140 * k + (3 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 140 * k + 14 = 140 * k + (3 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 140 * k + 15 = 140 * k + (3 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 140 * k + 16 = 140 * k + (3 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 140 * k + 17 = 140 * k + (3 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 140 * k + 18 = 140 * k + (3 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (140 * k + 19) = 456 * k + 61 ∧
    a (140 * k + 20) = 456 * k + 62 ∧
    a (140 * k + 21) = 456 * k + 69 ∧
    a (140 * k + 22) = 456 * k + 72 ∧
    a (140 * k + 23) = 456 * k + 76 ∧
    a (140 * k + 24) = 456 * k + 79 ∧
    a (140 * k + 25) = 456 * k + 82 ∧
    a (140 * k + 26) = 456 * k + 83 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 19 = 140 * k + (3 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 140 * k + 20 = 140 * k + (3 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 140 * k + 21 = 140 * k + (3 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 140 * k + 22 = 140 * k + (3 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 140 * k + 23 = 140 * k + (3 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 140 * k + 24 = 140 * k + (3 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 140 * k + 25 = 140 * k + (3 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 140 * k + 26 = 140 * k + (3 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (140 * k + 27) = 456 * k + 84 ∧
    a (140 * k + 28) = 456 * k + 92 ∧
    a (140 * k + 29) = 456 * k + 99 ∧
    a (140 * k + 30) = 456 * k + 100 ∧
    a (140 * k + 31) = 456 * k + 97 ∧
    a (140 * k + 32) = 456 * k + 100 ∧
    a (140 * k + 33) = 456 * k + 110 ∧
    a (140 * k + 34) = 456 * k + 115 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 27 = 140 * k + (3 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 140 * k + 28 = 140 * k + (3 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 140 * k + 29 = 140 * k + (3 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 140 * k + 30 = 140 * k + (3 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 140 * k + 31 = 140 * k + (3 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 140 * k + 32 = 140 * k + (3 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 140 * k + 33 = 140 * k + (3 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 140 * k + 34 = 140 * k + (3 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (140 * k + 35) = 456 * k + 112 ∧
    a (140 * k + 36) = 456 * k + 113 ∧
    a (140 * k + 37) = 456 * k + 122 ∧
    a (140 * k + 38) = 456 * k + 128 ∧
    a (140 * k + 39) = 456 * k + 127 ∧
    a (140 * k + 40) = 456 * k + 126 ∧
    a (140 * k + 41) = 456 * k + 133 ∧
    a (140 * k + 42) = 456 * k + 138 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 35 = 140 * k + (3 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 140 * k + 36 = 140 * k + (3 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 140 * k + 37 = 140 * k + (3 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 140 * k + 38 = 140 * k + (3 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 140 * k + 39 = 140 * k + (3 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 140 * k + 40 = 140 * k + (3 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 140 * k + 41 = 140 * k + (3 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 140 * k + 42 = 140 * k + (3 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (140 * k + 43) = 456 * k + 140 ∧
    a (140 * k + 44) = 456 * k + 145 ∧
    a (140 * k + 45) = 456 * k + 148 ∧
    a (140 * k + 46) = 456 * k + 149 ∧
    a (140 * k + 47) = 456 * k + 148 ∧
    a (140 * k + 48) = 456 * k + 156 ∧
    a (140 * k + 49) = 456 * k + 165 ∧
    a (140 * k + 50) = 456 * k + 164 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 43 = 140 * k + (3 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 140 * k + 44 = 140 * k + (3 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 140 * k + 45 = 140 * k + (3 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 140 * k + 46 = 140 * k + (3 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 140 * k + 47 = 140 * k + (3 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 140 * k + 48 = 140 * k + (3 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 140 * k + 49 = 140 * k + (3 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 140 * k + 50 = 140 * k + (3 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (140 * k + 51) = 456 * k + 163 ∧
    a (140 * k + 52) = 456 * k + 166 ∧
    a (140 * k + 53) = 456 * k + 176 ∧
    a (140 * k + 54) = 456 * k + 179 ∧
    a (140 * k + 55) = 456 * k + 176 ∧
    a (140 * k + 56) = 456 * k + 179 ∧
    a (140 * k + 57) = 456 * k + 186 ∧
    a (140 * k + 58) = 456 * k + 194 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 51 = 140 * k + (3 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 140 * k + 52 = 140 * k + (3 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 140 * k + 53 = 140 * k + (3 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 140 * k + 54 = 140 * k + (3 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 140 * k + 55 = 140 * k + (3 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 140 * k + 56 = 140 * k + (3 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 140 * k + 57 = 140 * k + (3 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 140 * k + 58 = 140 * k + (3 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (140 * k + 59) = 456 * k + 193 ∧
    a (140 * k + 60) = 456 * k + 192 ∧
    a (140 * k + 61) = 456 * k + 197 ∧
    a (140 * k + 62) = 456 * k + 202 ∧
    a (140 * k + 63) = 456 * k + 206 ∧
    a (140 * k + 64) = 456 * k + 209 ∧
    a (140 * k + 65) = 456 * k + 214 ∧
    a (140 * k + 66) = 456 * k + 215 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 59 = 140 * k + (3 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 140 * k + 60 = 140 * k + (3 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 140 * k + 61 = 140 * k + (3 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 140 * k + 62 = 140 * k + (3 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 140 * k + 63 = 140 * k + (3 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 140 * k + 64 = 140 * k + (3 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 140 * k + 65 = 140 * k + (3 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 140 * k + 66 = 140 * k + (3 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (140 * k + 67) = 456 * k + 214 ∧
    a (140 * k + 68) = 456 * k + 220 ∧
    a (140 * k + 69) = 456 * k + 229 ∧
    a (140 * k + 70) = 456 * k + 230 ∧
    a (140 * k + 71) = 456 * k + 227 ∧
    a (140 * k + 72) = 456 * k + 232 ∧
    a (140 * k + 73) = 456 * k + 242 ∧
    a (140 * k + 74) = 456 * k + 245 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 67 = 140 * k + (3 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 140 * k + 68 = 140 * k + (3 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 140 * k + 69 = 140 * k + (3 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 140 * k + 70 = 140 * k + (3 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 140 * k + 71 = 140 * k + (3 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 140 * k + 72 = 140 * k + (3 + 69) from rfl, b_res k 69 (by decide), c138, c139]
  · rw [show 140 * k + 73 = 140 * k + (3 + 70) from rfl, b_res k 70 (by decide), c140, c141]
  · rw [show 140 * k + 74 = 140 * k + (3 + 71) from rfl, b_res k 71 (by decide), c142, c143]

theorem a_closed9 (k : ℕ) :
    a (140 * k + 75) = 456 * k + 240 ∧
    a (140 * k + 76) = 456 * k + 243 ∧
    a (140 * k + 77) = 456 * k + 252 ∧
    a (140 * k + 78) = 456 * k + 258 ∧
    a (140 * k + 79) = 456 * k + 259 ∧
    a (140 * k + 80) = 456 * k + 258 ∧
    a (140 * k + 81) = 456 * k + 263 ∧
    a (140 * k + 82) = 456 * k + 266 := by
  obtain ⟨c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159⟩ := closedK9.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 75 = 140 * k + (3 + 72) from rfl, b_res k 72 (by decide), c144, c145]
  · rw [show 140 * k + 76 = 140 * k + (3 + 73) from rfl, b_res k 73 (by decide), c146, c147]
  · rw [show 140 * k + 77 = 140 * k + (3 + 74) from rfl, b_res k 74 (by decide), c148, c149]
  · rw [show 140 * k + 78 = 140 * k + (3 + 75) from rfl, b_res k 75 (by decide), c150, c151]
  · rw [show 140 * k + 79 = 140 * k + (3 + 76) from rfl, b_res k 76 (by decide), c152, c153]
  · rw [show 140 * k + 80 = 140 * k + (3 + 77) from rfl, b_res k 77 (by decide), c154, c155]
  · rw [show 140 * k + 81 = 140 * k + (3 + 78) from rfl, b_res k 78 (by decide), c156, c157]
  · rw [show 140 * k + 82 = 140 * k + (3 + 79) from rfl, b_res k 79 (by decide), c158, c159]

theorem a_closed10 (k : ℕ) :
    a (140 * k + 83) = 456 * k + 270 ∧
    a (140 * k + 84) = 456 * k + 275 ∧
    a (140 * k + 85) = 456 * k + 278 ∧
    a (140 * k + 86) = 456 * k + 281 ∧
    a (140 * k + 87) = 456 * k + 280 ∧
    a (140 * k + 88) = 456 * k + 286 ∧
    a (140 * k + 89) = 456 * k + 293 ∧
    a (140 * k + 90) = 456 * k + 294 := by
  obtain ⟨c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175⟩ := closedK10.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 83 = 140 * k + (3 + 80) from rfl, b_res k 80 (by decide), c160, c161]
  · rw [show 140 * k + 84 = 140 * k + (3 + 81) from rfl, b_res k 81 (by decide), c162, c163]
  · rw [show 140 * k + 85 = 140 * k + (3 + 82) from rfl, b_res k 82 (by decide), c164, c165]
  · rw [show 140 * k + 86 = 140 * k + (3 + 83) from rfl, b_res k 83 (by decide), c166, c167]
  · rw [show 140 * k + 87 = 140 * k + (3 + 84) from rfl, b_res k 84 (by decide), c168, c169]
  · rw [show 140 * k + 88 = 140 * k + (3 + 85) from rfl, b_res k 85 (by decide), c170, c171]
  · rw [show 140 * k + 89 = 140 * k + (3 + 86) from rfl, b_res k 86 (by decide), c172, c173]
  · rw [show 140 * k + 90 = 140 * k + (3 + 87) from rfl, b_res k 87 (by decide), c174, c175]

theorem a_closed11 (k : ℕ) :
    a (140 * k + 91) = 456 * k + 293 ∧
    a (140 * k + 92) = 456 * k + 296 ∧
    a (140 * k + 93) = 456 * k + 308 ∧
    a (140 * k + 94) = 456 * k + 311 ∧
    a (140 * k + 95) = 456 * k + 306 ∧
    a (140 * k + 96) = 456 * k + 307 ∧
    a (140 * k + 97) = 456 * k + 316 ∧
    a (140 * k + 98) = 456 * k + 324 := by
  obtain ⟨c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191⟩ := closedK11.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 91 = 140 * k + (3 + 88) from rfl, b_res k 88 (by decide), c176, c177]
  · rw [show 140 * k + 92 = 140 * k + (3 + 89) from rfl, b_res k 89 (by decide), c178, c179]
  · rw [show 140 * k + 93 = 140 * k + (3 + 90) from rfl, b_res k 90 (by decide), c180, c181]
  · rw [show 140 * k + 94 = 140 * k + (3 + 91) from rfl, b_res k 91 (by decide), c182, c183]
  · rw [show 140 * k + 95 = 140 * k + (3 + 92) from rfl, b_res k 92 (by decide), c184, c185]
  · rw [show 140 * k + 96 = 140 * k + (3 + 93) from rfl, b_res k 93 (by decide), c186, c187]
  · rw [show 140 * k + 97 = 140 * k + (3 + 94) from rfl, b_res k 94 (by decide), c188, c189]
  · rw [show 140 * k + 98 = 140 * k + (3 + 95) from rfl, b_res k 95 (by decide), c190, c191]

theorem a_closed12 (k : ℕ) :
    a (140 * k + 99) = 456 * k + 323 ∧
    a (140 * k + 100) = 456 * k + 324 ∧
    a (140 * k + 101) = 456 * k + 329 ∧
    a (140 * k + 102) = 456 * k + 332 ∧
    a (140 * k + 103) = 456 * k + 334 ∧
    a (140 * k + 104) = 456 * k + 339 ∧
    a (140 * k + 105) = 456 * k + 344 ∧
    a (140 * k + 106) = 456 * k + 345 := by
  obtain ⟨c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207⟩ := closedK12.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 99 = 140 * k + (3 + 96) from rfl, b_res k 96 (by decide), c192, c193]
  · rw [show 140 * k + 100 = 140 * k + (3 + 97) from rfl, b_res k 97 (by decide), c194, c195]
  · rw [show 140 * k + 101 = 140 * k + (3 + 98) from rfl, b_res k 98 (by decide), c196, c197]
  · rw [show 140 * k + 102 = 140 * k + (3 + 99) from rfl, b_res k 99 (by decide), c198, c199]
  · rw [show 140 * k + 103 = 140 * k + (3 + 100) from rfl, b_res k 100 (by decide), c200, c201]
  · rw [show 140 * k + 104 = 140 * k + (3 + 101) from rfl, b_res k 101 (by decide), c202, c203]
  · rw [show 140 * k + 105 = 140 * k + (3 + 102) from rfl, b_res k 102 (by decide), c204, c205]
  · rw [show 140 * k + 106 = 140 * k + (3 + 103) from rfl, b_res k 103 (by decide), c206, c207]

theorem a_closed13 (k : ℕ) :
    a (140 * k + 107) = 456 * k + 346 ∧
    a (140 * k + 108) = 456 * k + 352 ∧
    a (140 * k + 109) = 456 * k + 359 ∧
    a (140 * k + 110) = 456 * k + 358 ∧
    a (140 * k + 111) = 456 * k + 357 ∧
    a (140 * k + 112) = 456 * k + 362 ∧
    a (140 * k + 113) = 456 * k + 372 ∧
    a (140 * k + 114) = 456 * k + 377 := by
  obtain ⟨c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223⟩ := closedK13.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 107 = 140 * k + (3 + 104) from rfl, b_res k 104 (by decide), c208, c209]
  · rw [show 140 * k + 108 = 140 * k + (3 + 105) from rfl, b_res k 105 (by decide), c210, c211]
  · rw [show 140 * k + 109 = 140 * k + (3 + 106) from rfl, b_res k 106 (by decide), c212, c213]
  · rw [show 140 * k + 110 = 140 * k + (3 + 107) from rfl, b_res k 107 (by decide), c214, c215]
  · rw [show 140 * k + 111 = 140 * k + (3 + 108) from rfl, b_res k 108 (by decide), c216, c217]
  · rw [show 140 * k + 112 = 140 * k + (3 + 109) from rfl, b_res k 109 (by decide), c218, c219]
  · rw [show 140 * k + 113 = 140 * k + (3 + 110) from rfl, b_res k 110 (by decide), c220, c221]
  · rw [show 140 * k + 114 = 140 * k + (3 + 111) from rfl, b_res k 111 (by decide), c222, c223]

theorem a_closed14 (k : ℕ) :
    a (140 * k + 115) = 456 * k + 372 ∧
    a (140 * k + 116) = 456 * k + 373 ∧
    a (140 * k + 117) = 456 * k + 380 ∧
    a (140 * k + 118) = 456 * k + 388 ∧
    a (140 * k + 119) = 456 * k + 389 ∧
    a (140 * k + 120) = 456 * k + 388 ∧
    a (140 * k + 121) = 456 * k + 395 ∧
    a (140 * k + 122) = 456 * k + 398 := by
  obtain ⟨c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239⟩ := closedK14.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 115 = 140 * k + (3 + 112) from rfl, b_res k 112 (by decide), c224, c225]
  · rw [show 140 * k + 116 = 140 * k + (3 + 113) from rfl, b_res k 113 (by decide), c226, c227]
  · rw [show 140 * k + 117 = 140 * k + (3 + 114) from rfl, b_res k 114 (by decide), c228, c229]
  · rw [show 140 * k + 118 = 140 * k + (3 + 115) from rfl, b_res k 115 (by decide), c230, c231]
  · rw [show 140 * k + 119 = 140 * k + (3 + 116) from rfl, b_res k 116 (by decide), c232, c233]
  · rw [show 140 * k + 120 = 140 * k + (3 + 117) from rfl, b_res k 117 (by decide), c234, c235]
  · rw [show 140 * k + 121 = 140 * k + (3 + 118) from rfl, b_res k 118 (by decide), c236, c237]
  · rw [show 140 * k + 122 = 140 * k + (3 + 119) from rfl, b_res k 119 (by decide), c238, c239]

theorem a_closed15 (k : ℕ) :
    a (140 * k + 123) = 456 * k + 400 ∧
    a (140 * k + 124) = 456 * k + 403 ∧
    a (140 * k + 125) = 456 * k + 408 ∧
    a (140 * k + 126) = 456 * k + 411 ∧
    a (140 * k + 127) = 456 * k + 410 ∧
    a (140 * k + 128) = 456 * k + 418 ∧
    a (140 * k + 129) = 456 * k + 425 ∧
    a (140 * k + 130) = 456 * k + 424 := by
  obtain ⟨c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255⟩ := closedK15.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 123 = 140 * k + (3 + 120) from rfl, b_res k 120 (by decide), c240, c241]
  · rw [show 140 * k + 124 = 140 * k + (3 + 121) from rfl, b_res k 121 (by decide), c242, c243]
  · rw [show 140 * k + 125 = 140 * k + (3 + 122) from rfl, b_res k 122 (by decide), c244, c245]
  · rw [show 140 * k + 126 = 140 * k + (3 + 123) from rfl, b_res k 123 (by decide), c246, c247]
  · rw [show 140 * k + 127 = 140 * k + (3 + 124) from rfl, b_res k 124 (by decide), c248, c249]
  · rw [show 140 * k + 128 = 140 * k + (3 + 125) from rfl, b_res k 125 (by decide), c250, c251]
  · rw [show 140 * k + 129 = 140 * k + (3 + 126) from rfl, b_res k 126 (by decide), c252, c253]
  · rw [show 140 * k + 130 = 140 * k + (3 + 127) from rfl, b_res k 127 (by decide), c254, c255]

theorem a_closed16 (k : ℕ) :
    a (140 * k + 131) = 456 * k + 421 ∧
    a (140 * k + 132) = 456 * k + 426 ∧
    a (140 * k + 133) = 456 * k + 438 ∧
    a (140 * k + 134) = 456 * k + 441 ∧
    a (140 * k + 135) = 456 * k + 438 ∧
    a (140 * k + 136) = 456 * k + 439 ∧
    a (140 * k + 137) = 456 * k + 446 ∧
    a (140 * k + 138) = 456 * k + 452 := by
  obtain ⟨c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271⟩ := closedK16.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 131 = 140 * k + (3 + 128) from rfl, b_res k 128 (by decide), c256, c257]
  · rw [show 140 * k + 132 = 140 * k + (3 + 129) from rfl, b_res k 129 (by decide), c258, c259]
  · rw [show 140 * k + 133 = 140 * k + (3 + 130) from rfl, b_res k 130 (by decide), c260, c261]
  · rw [show 140 * k + 134 = 140 * k + (3 + 131) from rfl, b_res k 131 (by decide), c262, c263]
  · rw [show 140 * k + 135 = 140 * k + (3 + 132) from rfl, b_res k 132 (by decide), c264, c265]
  · rw [show 140 * k + 136 = 140 * k + (3 + 133) from rfl, b_res k 133 (by decide), c266, c267]
  · rw [show 140 * k + 137 = 140 * k + (3 + 134) from rfl, b_res k 134 (by decide), c268, c269]
  · rw [show 140 * k + 138 = 140 * k + (3 + 135) from rfl, b_res k 135 (by decide), c270, c271]

theorem a_closed17 (k : ℕ) :
    a (140 * k + 139) = 456 * k + 453 ∧
    a (140 * k + 140) = 456 * k + 454 ∧
    a (140 * k + 141) = 456 * k + 459 ∧
    a (140 * k + 142) = 456 * k + 464 := by
  obtain ⟨c272, c273, c274, c275, c276, c277, c278, c279⟩ := closedK17.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 139 = 140 * k + (3 + 136) from rfl, b_res k 136 (by decide), c272, c273]
  · rw [show 140 * k + 140 = 140 * k + (3 + 137) from rfl, b_res k 137 (by decide), c274, c275]
  · rw [show 140 * k + 141 = 140 * k + (3 + 138) from rfl, b_res k 138 (by decide), c276, c277]
  · rw [show 140 * k + 142 = 140 * k + (3 + 139) from rfl, b_res k 139 (by decide), c278, c279]

/-- The closed form per residue of n mod 140, for n ≥ 3. -/
theorem a_closed (k : ℕ) :
    a (140 * k + 3) = 456 * k + 10 ∧
    a (140 * k + 4) = 456 * k + 13 ∧
    a (140 * k + 5) = 456 * k + 16 ∧
    a (140 * k + 6) = 456 * k + 19 ∧
    a (140 * k + 7) = 456 * k + 20 ∧
    a (140 * k + 8) = 456 * k + 26 ∧
    a (140 * k + 9) = 456 * k + 35 ∧
    a (140 * k + 10) = 456 * k + 34 ∧
    a (140 * k + 11) = 456 * k + 31 ∧
    a (140 * k + 12) = 456 * k + 34 ∧
    a (140 * k + 13) = 456 * k + 46 ∧
    a (140 * k + 14) = 456 * k + 51 ∧
    a (140 * k + 15) = 456 * k + 46 ∧
    a (140 * k + 16) = 456 * k + 49 ∧
    a (140 * k + 17) = 456 * k + 56 ∧
    a (140 * k + 18) = 456 * k + 62 ∧
    a (140 * k + 19) = 456 * k + 61 ∧
    a (140 * k + 20) = 456 * k + 62 ∧
    a (140 * k + 21) = 456 * k + 69 ∧
    a (140 * k + 22) = 456 * k + 72 ∧
    a (140 * k + 23) = 456 * k + 76 ∧
    a (140 * k + 24) = 456 * k + 79 ∧
    a (140 * k + 25) = 456 * k + 82 ∧
    a (140 * k + 26) = 456 * k + 83 ∧
    a (140 * k + 27) = 456 * k + 84 ∧
    a (140 * k + 28) = 456 * k + 92 ∧
    a (140 * k + 29) = 456 * k + 99 ∧
    a (140 * k + 30) = 456 * k + 100 ∧
    a (140 * k + 31) = 456 * k + 97 ∧
    a (140 * k + 32) = 456 * k + 100 ∧
    a (140 * k + 33) = 456 * k + 110 ∧
    a (140 * k + 34) = 456 * k + 115 ∧
    a (140 * k + 35) = 456 * k + 112 ∧
    a (140 * k + 36) = 456 * k + 113 ∧
    a (140 * k + 37) = 456 * k + 122 ∧
    a (140 * k + 38) = 456 * k + 128 ∧
    a (140 * k + 39) = 456 * k + 127 ∧
    a (140 * k + 40) = 456 * k + 126 ∧
    a (140 * k + 41) = 456 * k + 133 ∧
    a (140 * k + 42) = 456 * k + 138 ∧
    a (140 * k + 43) = 456 * k + 140 ∧
    a (140 * k + 44) = 456 * k + 145 ∧
    a (140 * k + 45) = 456 * k + 148 ∧
    a (140 * k + 46) = 456 * k + 149 ∧
    a (140 * k + 47) = 456 * k + 148 ∧
    a (140 * k + 48) = 456 * k + 156 ∧
    a (140 * k + 49) = 456 * k + 165 ∧
    a (140 * k + 50) = 456 * k + 164 ∧
    a (140 * k + 51) = 456 * k + 163 ∧
    a (140 * k + 52) = 456 * k + 166 ∧
    a (140 * k + 53) = 456 * k + 176 ∧
    a (140 * k + 54) = 456 * k + 179 ∧
    a (140 * k + 55) = 456 * k + 176 ∧
    a (140 * k + 56) = 456 * k + 179 ∧
    a (140 * k + 57) = 456 * k + 186 ∧
    a (140 * k + 58) = 456 * k + 194 ∧
    a (140 * k + 59) = 456 * k + 193 ∧
    a (140 * k + 60) = 456 * k + 192 ∧
    a (140 * k + 61) = 456 * k + 197 ∧
    a (140 * k + 62) = 456 * k + 202 ∧
    a (140 * k + 63) = 456 * k + 206 ∧
    a (140 * k + 64) = 456 * k + 209 ∧
    a (140 * k + 65) = 456 * k + 214 ∧
    a (140 * k + 66) = 456 * k + 215 ∧
    a (140 * k + 67) = 456 * k + 214 ∧
    a (140 * k + 68) = 456 * k + 220 ∧
    a (140 * k + 69) = 456 * k + 229 ∧
    a (140 * k + 70) = 456 * k + 230 ∧
    a (140 * k + 71) = 456 * k + 227 ∧
    a (140 * k + 72) = 456 * k + 232 ∧
    a (140 * k + 73) = 456 * k + 242 ∧
    a (140 * k + 74) = 456 * k + 245 ∧
    a (140 * k + 75) = 456 * k + 240 ∧
    a (140 * k + 76) = 456 * k + 243 ∧
    a (140 * k + 77) = 456 * k + 252 ∧
    a (140 * k + 78) = 456 * k + 258 ∧
    a (140 * k + 79) = 456 * k + 259 ∧
    a (140 * k + 80) = 456 * k + 258 ∧
    a (140 * k + 81) = 456 * k + 263 ∧
    a (140 * k + 82) = 456 * k + 266 ∧
    a (140 * k + 83) = 456 * k + 270 ∧
    a (140 * k + 84) = 456 * k + 275 ∧
    a (140 * k + 85) = 456 * k + 278 ∧
    a (140 * k + 86) = 456 * k + 281 ∧
    a (140 * k + 87) = 456 * k + 280 ∧
    a (140 * k + 88) = 456 * k + 286 ∧
    a (140 * k + 89) = 456 * k + 293 ∧
    a (140 * k + 90) = 456 * k + 294 ∧
    a (140 * k + 91) = 456 * k + 293 ∧
    a (140 * k + 92) = 456 * k + 296 ∧
    a (140 * k + 93) = 456 * k + 308 ∧
    a (140 * k + 94) = 456 * k + 311 ∧
    a (140 * k + 95) = 456 * k + 306 ∧
    a (140 * k + 96) = 456 * k + 307 ∧
    a (140 * k + 97) = 456 * k + 316 ∧
    a (140 * k + 98) = 456 * k + 324 ∧
    a (140 * k + 99) = 456 * k + 323 ∧
    a (140 * k + 100) = 456 * k + 324 ∧
    a (140 * k + 101) = 456 * k + 329 ∧
    a (140 * k + 102) = 456 * k + 332 ∧
    a (140 * k + 103) = 456 * k + 334 ∧
    a (140 * k + 104) = 456 * k + 339 ∧
    a (140 * k + 105) = 456 * k + 344 ∧
    a (140 * k + 106) = 456 * k + 345 ∧
    a (140 * k + 107) = 456 * k + 346 ∧
    a (140 * k + 108) = 456 * k + 352 ∧
    a (140 * k + 109) = 456 * k + 359 ∧
    a (140 * k + 110) = 456 * k + 358 ∧
    a (140 * k + 111) = 456 * k + 357 ∧
    a (140 * k + 112) = 456 * k + 362 ∧
    a (140 * k + 113) = 456 * k + 372 ∧
    a (140 * k + 114) = 456 * k + 377 ∧
    a (140 * k + 115) = 456 * k + 372 ∧
    a (140 * k + 116) = 456 * k + 373 ∧
    a (140 * k + 117) = 456 * k + 380 ∧
    a (140 * k + 118) = 456 * k + 388 ∧
    a (140 * k + 119) = 456 * k + 389 ∧
    a (140 * k + 120) = 456 * k + 388 ∧
    a (140 * k + 121) = 456 * k + 395 ∧
    a (140 * k + 122) = 456 * k + 398 ∧
    a (140 * k + 123) = 456 * k + 400 ∧
    a (140 * k + 124) = 456 * k + 403 ∧
    a (140 * k + 125) = 456 * k + 408 ∧
    a (140 * k + 126) = 456 * k + 411 ∧
    a (140 * k + 127) = 456 * k + 410 ∧
    a (140 * k + 128) = 456 * k + 418 ∧
    a (140 * k + 129) = 456 * k + 425 ∧
    a (140 * k + 130) = 456 * k + 424 ∧
    a (140 * k + 131) = 456 * k + 421 ∧
    a (140 * k + 132) = 456 * k + 426 ∧
    a (140 * k + 133) = 456 * k + 438 ∧
    a (140 * k + 134) = 456 * k + 441 ∧
    a (140 * k + 135) = 456 * k + 438 ∧
    a (140 * k + 136) = 456 * k + 439 ∧
    a (140 * k + 137) = 456 * k + 446 ∧
    a (140 * k + 138) = 456 * k + 452 ∧
    a (140 * k + 139) = 456 * k + 453 ∧
    a (140 * k + 140) = 456 * k + 454 ∧
    a (140 * k + 141) = 456 * k + 459 ∧
    a (140 * k + 142) = 456 * k + 464 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15⟩ := a_closed1 k
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23⟩ := a_closed2 k
  obtain ⟨x24, x25, x26, x27, x28, x29, x30, x31⟩ := a_closed3 k
  obtain ⟨x32, x33, x34, x35, x36, x37, x38, x39⟩ := a_closed4 k
  obtain ⟨x40, x41, x42, x43, x44, x45, x46, x47⟩ := a_closed5 k
  obtain ⟨x48, x49, x50, x51, x52, x53, x54, x55⟩ := a_closed6 k
  obtain ⟨x56, x57, x58, x59, x60, x61, x62, x63⟩ := a_closed7 k
  obtain ⟨x64, x65, x66, x67, x68, x69, x70, x71⟩ := a_closed8 k
  obtain ⟨x72, x73, x74, x75, x76, x77, x78, x79⟩ := a_closed9 k
  obtain ⟨x80, x81, x82, x83, x84, x85, x86, x87⟩ := a_closed10 k
  obtain ⟨x88, x89, x90, x91, x92, x93, x94, x95⟩ := a_closed11 k
  obtain ⟨x96, x97, x98, x99, x100, x101, x102, x103⟩ := a_closed12 k
  obtain ⟨x104, x105, x106, x107, x108, x109, x110, x111⟩ := a_closed13 k
  obtain ⟨x112, x113, x114, x115, x116, x117, x118, x119⟩ := a_closed14 k
  obtain ⟨x120, x121, x122, x123, x124, x125, x126, x127⟩ := a_closed15 k
  obtain ⟨x128, x129, x130, x131, x132, x133, x134, x135⟩ := a_closed16 k
  obtain ⟨x136, x137, x138, x139⟩ := a_closed17 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, x134, x135, x136, x137, x138, x139⟩

def controlsK : PLift ((List.range 50).map b = [1, 3, 6, 10, 13, 16, 19, 20, 26, 35, 34, 31, 34, 46, 51, 46, 49, 56, 62, 61, 62, 69, 72, 76, 79, 82, 83, 84, 92, 99, 100, 97, 100, 110, 115, 112, 113, 122, 128, 127, 126, 133, 138, 140, 145, 148, 149, 148, 156, 165]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 3, 6, 10, 13, 16, 19, 20, 26, 35, 34, 31, 34, 46, 51, 46, 49, 56, 62, 61, 62, 69, 72, 76, 79, 82, 83, 84, 92, 99, 100, 97, 100, 110, 115, 112, 113, 122, 128, 127, 126, 133, 138, 140, 145, 148, 149, 148, 156, 165] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 140 → dv (t + 14) + dv (t + 12) + dv (t + 2) + dv (t + 0) = dv (t + 9) + 2 * dv (t + 7) + dv (t + 5)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 140 → dv (t + 14) + dv (t + 12) + dv (t + 2) + dv (t + 0) = dv (t + 9) + 2 * dv (t + 7) + dv (t + 5) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 14) : ℤ) = -(dv (t + 12) : ℤ) + (dv (t + 9) : ℤ) + 2 * (dv (t + 7) : ℤ) + (dv (t + 5) : ℤ) - (dv (t + 2) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 140 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 2, e 5, e 7, e 9, e 12, e 14]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 140) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 140 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 140 → b (q + 17) + b (q + 15) + b (q + 5) + b (q + 3) = b (q + 12) + 2 * b (q + 10) + b (q + 8)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 140 → b (q + 17) + b (q + 15) + b (q + 5) + b (q + 3) = b (q + 12) + 2 * b (q + 10) + b (q + 8) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 17) : ℤ) = -b (q + 15) + b (q + 12) + 2 * b (q + 10) + b (q + 8) - b (q + 5) - b (q + 3) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 140 ∨ 140 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 140 := ⟨q - 140, by omega⟩
      have h0 : (b (v + 17) : ℤ) = -b (v + 15) + b (v + 12) + 2 * b (v + 10) + b (v + 8) - b (v + 5) - b (v + 3) := ih (v + 0) (by omega)
      have hd := drec v
      have s3 : (b (v + 143) : ℤ) = b (v + 3) + dv (v + 0) := by
        have h := b_step (v + 3) (le_trans (by decide : 3 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 140 = v + 143 from Nat.add_assoc _ _ _,
          show v + 3 - 3 = v + 0 from Nat.add_sub_assoc (by decide : 3 ≤ 3) v] at h
        exact_mod_cast h
      have s5 : (b (v + 145) : ℤ) = b (v + 5) + dv (v + 2) := by
        have h := b_step (v + 5) (le_trans (by decide : 3 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 140 = v + 145 from Nat.add_assoc _ _ _,
          show v + 5 - 3 = v + 2 from Nat.add_sub_assoc (by decide : 3 ≤ 5) v] at h
        exact_mod_cast h
      have s8 : (b (v + 148) : ℤ) = b (v + 8) + dv (v + 5) := by
        have h := b_step (v + 8) (le_trans (by decide : 3 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 140 = v + 148 from Nat.add_assoc _ _ _,
          show v + 8 - 3 = v + 5 from Nat.add_sub_assoc (by decide : 3 ≤ 8) v] at h
        exact_mod_cast h
      have s10 : (b (v + 150) : ℤ) = b (v + 10) + dv (v + 7) := by
        have h := b_step (v + 10) (le_trans (by decide : 3 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 140 = v + 150 from Nat.add_assoc _ _ _,
          show v + 10 - 3 = v + 7 from Nat.add_sub_assoc (by decide : 3 ≤ 10) v] at h
        exact_mod_cast h
      have s12 : (b (v + 152) : ℤ) = b (v + 12) + dv (v + 9) := by
        have h := b_step (v + 12) (le_trans (by decide : 3 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 140 = v + 152 from Nat.add_assoc _ _ _,
          show v + 12 - 3 = v + 9 from Nat.add_sub_assoc (by decide : 3 ≤ 12) v] at h
        exact_mod_cast h
      have s15 : (b (v + 155) : ℤ) = b (v + 15) + dv (v + 12) := by
        have h := b_step (v + 15) (le_trans (by decide : 3 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 140 = v + 155 from Nat.add_assoc _ _ _,
          show v + 15 - 3 = v + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) v] at h
        exact_mod_cast h
      have s17 : (b (v + 157) : ℤ) = b (v + 17) + dv (v + 14) := by
        have h := b_step (v + 17) (le_trans (by decide : 3 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 140 = v + 157 from Nat.add_assoc _ _ _,
          show v + 17 - 3 = v + 14 from Nat.add_sub_assoc (by decide : 3 ≤ 17) v] at h
        exact_mod_cast h
      show (b (v + 157) : ℤ) = -b (v + 155) + b (v + 152) + 2 * b (v + 150) + b (v + 148) - b (v + 145) - b (v + 143)
      linear_combination s17 - (-1) * s15 - (1) * s12 - (2) * s10 - (1) * s8 - (-1) * s5 - (-1) * s3 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 16 < n → (a n : ℤ) = -a (n - 2) + a (n - 5) + 2 * a (n - 7) + a (n - 9) - a (n - 12) - a (n - 14) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 17 := ⟨n - 17, by omega⟩
  rw [show q + 17 - 2 = q + 15 from Nat.add_sub_assoc (by decide : 2 ≤ 17) q, show q + 17 - 5 = q + 12 from Nat.add_sub_assoc (by decide : 5 ≤ 17) q, show q + 17 - 7 = q + 10 from Nat.add_sub_assoc (by decide : 7 ≤ 17) q, show q + 17 - 9 = q + 8 from Nat.add_sub_assoc (by decide : 9 ≤ 17) q, show q + 17 - 12 = q + 5 from Nat.add_sub_assoc (by decide : 12 ≤ 17) q, show q + 17 - 14 = q + 3 from Nat.add_sub_assoc (by decide : 14 ≤ 17) q]
  simp only [a_eq_b]
  exact b_recur q

/-- b (n - k) for k ≤ n, and [n = j]: the shapes of the coefficients of the g.f. -/
def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

/-- The coefficients of A * DEN and NUM agree below 17, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (b n) (bk n 2)) (bk n 12)) (bk n 14)) (Nat.mul 2 (ind n 16))

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 5) (Nat.mul 2 (bk n 7))) (bk n 9)) (ind n 0)) (Nat.mul 3 (ind n 1))) (Nat.mul 7 (ind n 2))) (Nat.mul 13 (ind n 3))) (Nat.mul 19 (ind n 4))) (Nat.mul 25 (ind n 5))) (Nat.mul 29 (ind n 6))) (Nat.mul 28 (ind n 7))) (Nat.mul 29 (ind n 8))) (Nat.mul 29 (ind n 9))) (Nat.mul 21 (ind n 10))) (Nat.mul 15 (ind n 11))) (Nat.mul 7 (ind n 12))) (Nat.mul 3 (ind n 13))) (ind n 14)

def gfK : PLift ((allR 17 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 17, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 17) :
    1 * (b (n) : ℚ) + 1 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) - 2 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) + 1 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 3 + (if n = 2 then (1 : ℚ) else 0) * 7 + (if n = 3 then (1 : ℚ) else 0) * 13 + (if n = 4 then (1 : ℚ) else 0) * 19 + (if n = 5 then (1 : ℚ) else 0) * 25 + (if n = 6 then (1 : ℚ) else 0) * 29 + (if n = 7 then (1 : ℚ) else 0) * 28 + (if n = 8 then (1 : ℚ) else 0) * 29 + (if n = 9 then (1 : ℚ) else 0) * 29 + (if n = 10 then (1 : ℚ) else 0) * 21 + (if n = 11 then (1 : ℚ) else 0) * 15 + (if n = 12 then (1 : ℚ) else 0) * 7 + (if n = 13 then (1 : ℚ) else 0) * 3 + (if n = 14 then (1 : ℚ) else 0) * 1 - (if n = 16 then (1 : ℚ) else 0) * 2 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 17 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 17) : ℚ) + 1 * (if 2 ≤ q + 17 then (b (q + 17 - 2) : ℚ) else 0) - 1 * (if 5 ≤ q + 17 then (b (q + 17 - 5) : ℚ) else 0) - 2 * (if 7 ≤ q + 17 then (b (q + 17 - 7) : ℚ) else 0) - 1 * (if 9 ≤ q + 17 then (b (q + 17 - 9) : ℚ) else 0) + 1 * (if 12 ≤ q + 17 then (b (q + 17 - 12) : ℚ) else 0) + 1 * (if 14 ≤ q + 17 then (b (q + 17 - 14) : ℚ) else 0) =
      (if q + 17 = 0 then (1 : ℚ) else 0) * 1 + (if q + 17 = 1 then (1 : ℚ) else 0) * 3 + (if q + 17 = 2 then (1 : ℚ) else 0) * 7 + (if q + 17 = 3 then (1 : ℚ) else 0) * 13 + (if q + 17 = 4 then (1 : ℚ) else 0) * 19 + (if q + 17 = 5 then (1 : ℚ) else 0) * 25 + (if q + 17 = 6 then (1 : ℚ) else 0) * 29 + (if q + 17 = 7 then (1 : ℚ) else 0) * 28 + (if q + 17 = 8 then (1 : ℚ) else 0) * 29 + (if q + 17 = 9 then (1 : ℚ) else 0) * 29 + (if q + 17 = 10 then (1 : ℚ) else 0) * 21 + (if q + 17 = 11 then (1 : ℚ) else 0) * 15 + (if q + 17 = 12 then (1 : ℚ) else 0) * 7 + (if q + 17 = 13 then (1 : ℚ) else 0) * 3 + (if q + 17 = 14 then (1 : ℚ) else 0) * 1 - (if q + 17 = 16 then (1 : ℚ) else 0) * 2 := by
  have h : (b (q + 17) : ℤ) = -b (q + 15) + b (q + 12) + 2 * b (q + 10) + b (q + 8) - b (q + 5) - b (q + 3) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 17 - 2 = q + 15 from Nat.add_sub_assoc (by decide : 2 ≤ 17) q, show q + 17 - 5 = q + 12 from Nat.add_sub_assoc (by decide : 5 ≤ 17) q, show q + 17 - 7 = q + 10 from Nat.add_sub_assoc (by decide : 7 ≤ 17) q, show q + 17 - 9 = q + 8 from Nat.add_sub_assoc (by decide : 9 ≤ 17) q, show q + 17 - 12 = q + 5 from Nat.add_sub_assoc (by decide : 12 ≤ 17) q, show q + 17 - 14 = q + 3 from Nat.add_sub_assoc (by decide : 14 ≤ 17) q, show 2 ≤ q + 17 from le_trans (by decide : 2 ≤ 17) (Nat.le_add_left 17 q), show 5 ≤ q + 17 from le_trans (by decide : 5 ≤ 17) (Nat.le_add_left 17 q), show 7 ≤ q + 17 from le_trans (by decide : 7 ≤ 17) (Nat.le_add_left 17 q), show 9 ≤ q + 17 from le_trans (by decide : 9 ≤ 17) (Nat.le_add_left 17 q), show 12 ≤ q + 17 from le_trans (by decide : 12 ≤ 17) (Nat.le_add_left 17 q), show 14 ≤ q + 17 from le_trans (by decide : 14 ≤ 17) (Nat.le_add_left 17 q), show ¬ q + 17 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 17) (Nat.le_add_left 17 q)), show ¬ q + 17 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 17) (Nat.le_add_left 17 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 14 + X ^ 12 - X ^ 9 - 2 * X ^ 7 - X ^ 5 + X ^ 2 + 1) = C 1 * A + C 1 * (A * X ^ 2) - C 1 * (A * X ^ 5) - C 2 * (A * X ^ 7) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 12) + C 1 * (A * X ^ 14) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-2 * X ^ 16 + X ^ 14 + 3 * X ^ 13 + 7 * X ^ 12 + 15 * X ^ 11 + 21 * X ^ 10 + 29 * X ^ 9 + 29 * X ^ 8 + 28 * X ^ 7 + 29 * X ^ 6 + 25 * X ^ 5 + 19 * X ^ 4 + 13 * X ^ 3 + 7 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 3 + X ^ 2 * C 7 + X ^ 3 * C 13 + X ^ 4 * C 19 + X ^ 5 * C 25 + X ^ 6 * C 29 + X ^ 7 * C 28 + X ^ 8 * C 29 + X ^ 9 * C 29 + X ^ 10 * C 21 + X ^ 11 * C 15 + X ^ 12 * C 7 + X ^ 13 * C 3 + X ^ 14 * C 1 - X ^ 16 * C 2 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 + X ^ 12 - X ^ 9 - 2 * X ^ 7 - X ^ 5 + X ^ 2 + 1) =
      -2 * X ^ 16 + X ^ 14 + 3 * X ^ 13 + 7 * X ^ 12 + 15 * X ^ 11 + 21 * X ^ 10 + 29 * X ^ 9 + 29 * X ^ 8 + 28 * X ^ 7 + 29 * X ^ 6 + 25 * X ^ 5 + 19 * X ^ 4 + 13 * X ^ 3 + 7 * X ^ 2 + 3 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 17 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 17 := ⟨n - 17, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 + X ^ 12 - X ^ 9 - 2 * X ^ 7 - X ^ 5 + X ^ 2 + 1) =
      -2 * X ^ 16 + X ^ 14 + 3 * X ^ 13 + 7 * X ^ 12 + 15 * X ^ 11 + 21 * X ^ 10 + 29 * X ^ 9 + 29 * X ^ 8 + 28 * X ^ 7 + 29 * X ^ 6 + 25 * X ^ 5 + 19 * X ^ 4 + 13 * X ^ 3 + 7 * X ^ 2 + 3 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 16 < n → (a n : ℤ) = -a (n - 2) + a (n - 5) + 2 * a (n - 7) + a (n - 9) - a (n - 12) - a (n - 14) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 3, 6, 10, 13, 16, 19, 20, 26, 35, 34, 31, 34, 46, 51, 46, 49, 56, 62, 61, 62, 69, 72, 76, 79, 82, 83, 84, 92, 99, 100, 97, 100, 110, 115, 112, 113, 122, 128, 127, 126, 133, 138, 140, 145, 148, 149, 148, 156, 165] := Count.controls

/-- The step a(n + 140) = a(n) + 456 for n ≥ 3. -/
theorem a_step (n : ℕ) (hn : 3 ≤ n) : a (n + 140) = a n + 456 := Count.a_step n hn

/-- The closed form per residue of n mod 140, for n ≥ 3. -/
theorem a_closed (k : ℕ) :
    a (140 * k + 3) = 456 * k + 10 ∧
    a (140 * k + 4) = 456 * k + 13 ∧
    a (140 * k + 5) = 456 * k + 16 ∧
    a (140 * k + 6) = 456 * k + 19 ∧
    a (140 * k + 7) = 456 * k + 20 ∧
    a (140 * k + 8) = 456 * k + 26 ∧
    a (140 * k + 9) = 456 * k + 35 ∧
    a (140 * k + 10) = 456 * k + 34 ∧
    a (140 * k + 11) = 456 * k + 31 ∧
    a (140 * k + 12) = 456 * k + 34 ∧
    a (140 * k + 13) = 456 * k + 46 ∧
    a (140 * k + 14) = 456 * k + 51 ∧
    a (140 * k + 15) = 456 * k + 46 ∧
    a (140 * k + 16) = 456 * k + 49 ∧
    a (140 * k + 17) = 456 * k + 56 ∧
    a (140 * k + 18) = 456 * k + 62 ∧
    a (140 * k + 19) = 456 * k + 61 ∧
    a (140 * k + 20) = 456 * k + 62 ∧
    a (140 * k + 21) = 456 * k + 69 ∧
    a (140 * k + 22) = 456 * k + 72 ∧
    a (140 * k + 23) = 456 * k + 76 ∧
    a (140 * k + 24) = 456 * k + 79 ∧
    a (140 * k + 25) = 456 * k + 82 ∧
    a (140 * k + 26) = 456 * k + 83 ∧
    a (140 * k + 27) = 456 * k + 84 ∧
    a (140 * k + 28) = 456 * k + 92 ∧
    a (140 * k + 29) = 456 * k + 99 ∧
    a (140 * k + 30) = 456 * k + 100 ∧
    a (140 * k + 31) = 456 * k + 97 ∧
    a (140 * k + 32) = 456 * k + 100 ∧
    a (140 * k + 33) = 456 * k + 110 ∧
    a (140 * k + 34) = 456 * k + 115 ∧
    a (140 * k + 35) = 456 * k + 112 ∧
    a (140 * k + 36) = 456 * k + 113 ∧
    a (140 * k + 37) = 456 * k + 122 ∧
    a (140 * k + 38) = 456 * k + 128 ∧
    a (140 * k + 39) = 456 * k + 127 ∧
    a (140 * k + 40) = 456 * k + 126 ∧
    a (140 * k + 41) = 456 * k + 133 ∧
    a (140 * k + 42) = 456 * k + 138 ∧
    a (140 * k + 43) = 456 * k + 140 ∧
    a (140 * k + 44) = 456 * k + 145 ∧
    a (140 * k + 45) = 456 * k + 148 ∧
    a (140 * k + 46) = 456 * k + 149 ∧
    a (140 * k + 47) = 456 * k + 148 ∧
    a (140 * k + 48) = 456 * k + 156 ∧
    a (140 * k + 49) = 456 * k + 165 ∧
    a (140 * k + 50) = 456 * k + 164 ∧
    a (140 * k + 51) = 456 * k + 163 ∧
    a (140 * k + 52) = 456 * k + 166 ∧
    a (140 * k + 53) = 456 * k + 176 ∧
    a (140 * k + 54) = 456 * k + 179 ∧
    a (140 * k + 55) = 456 * k + 176 ∧
    a (140 * k + 56) = 456 * k + 179 ∧
    a (140 * k + 57) = 456 * k + 186 ∧
    a (140 * k + 58) = 456 * k + 194 ∧
    a (140 * k + 59) = 456 * k + 193 ∧
    a (140 * k + 60) = 456 * k + 192 ∧
    a (140 * k + 61) = 456 * k + 197 ∧
    a (140 * k + 62) = 456 * k + 202 ∧
    a (140 * k + 63) = 456 * k + 206 ∧
    a (140 * k + 64) = 456 * k + 209 ∧
    a (140 * k + 65) = 456 * k + 214 ∧
    a (140 * k + 66) = 456 * k + 215 ∧
    a (140 * k + 67) = 456 * k + 214 ∧
    a (140 * k + 68) = 456 * k + 220 ∧
    a (140 * k + 69) = 456 * k + 229 ∧
    a (140 * k + 70) = 456 * k + 230 ∧
    a (140 * k + 71) = 456 * k + 227 ∧
    a (140 * k + 72) = 456 * k + 232 ∧
    a (140 * k + 73) = 456 * k + 242 ∧
    a (140 * k + 74) = 456 * k + 245 ∧
    a (140 * k + 75) = 456 * k + 240 ∧
    a (140 * k + 76) = 456 * k + 243 ∧
    a (140 * k + 77) = 456 * k + 252 ∧
    a (140 * k + 78) = 456 * k + 258 ∧
    a (140 * k + 79) = 456 * k + 259 ∧
    a (140 * k + 80) = 456 * k + 258 ∧
    a (140 * k + 81) = 456 * k + 263 ∧
    a (140 * k + 82) = 456 * k + 266 ∧
    a (140 * k + 83) = 456 * k + 270 ∧
    a (140 * k + 84) = 456 * k + 275 ∧
    a (140 * k + 85) = 456 * k + 278 ∧
    a (140 * k + 86) = 456 * k + 281 ∧
    a (140 * k + 87) = 456 * k + 280 ∧
    a (140 * k + 88) = 456 * k + 286 ∧
    a (140 * k + 89) = 456 * k + 293 ∧
    a (140 * k + 90) = 456 * k + 294 ∧
    a (140 * k + 91) = 456 * k + 293 ∧
    a (140 * k + 92) = 456 * k + 296 ∧
    a (140 * k + 93) = 456 * k + 308 ∧
    a (140 * k + 94) = 456 * k + 311 ∧
    a (140 * k + 95) = 456 * k + 306 ∧
    a (140 * k + 96) = 456 * k + 307 ∧
    a (140 * k + 97) = 456 * k + 316 ∧
    a (140 * k + 98) = 456 * k + 324 ∧
    a (140 * k + 99) = 456 * k + 323 ∧
    a (140 * k + 100) = 456 * k + 324 ∧
    a (140 * k + 101) = 456 * k + 329 ∧
    a (140 * k + 102) = 456 * k + 332 ∧
    a (140 * k + 103) = 456 * k + 334 ∧
    a (140 * k + 104) = 456 * k + 339 ∧
    a (140 * k + 105) = 456 * k + 344 ∧
    a (140 * k + 106) = 456 * k + 345 ∧
    a (140 * k + 107) = 456 * k + 346 ∧
    a (140 * k + 108) = 456 * k + 352 ∧
    a (140 * k + 109) = 456 * k + 359 ∧
    a (140 * k + 110) = 456 * k + 358 ∧
    a (140 * k + 111) = 456 * k + 357 ∧
    a (140 * k + 112) = 456 * k + 362 ∧
    a (140 * k + 113) = 456 * k + 372 ∧
    a (140 * k + 114) = 456 * k + 377 ∧
    a (140 * k + 115) = 456 * k + 372 ∧
    a (140 * k + 116) = 456 * k + 373 ∧
    a (140 * k + 117) = 456 * k + 380 ∧
    a (140 * k + 118) = 456 * k + 388 ∧
    a (140 * k + 119) = 456 * k + 389 ∧
    a (140 * k + 120) = 456 * k + 388 ∧
    a (140 * k + 121) = 456 * k + 395 ∧
    a (140 * k + 122) = 456 * k + 398 ∧
    a (140 * k + 123) = 456 * k + 400 ∧
    a (140 * k + 124) = 456 * k + 403 ∧
    a (140 * k + 125) = 456 * k + 408 ∧
    a (140 * k + 126) = 456 * k + 411 ∧
    a (140 * k + 127) = 456 * k + 410 ∧
    a (140 * k + 128) = 456 * k + 418 ∧
    a (140 * k + 129) = 456 * k + 425 ∧
    a (140 * k + 130) = 456 * k + 424 ∧
    a (140 * k + 131) = 456 * k + 421 ∧
    a (140 * k + 132) = 456 * k + 426 ∧
    a (140 * k + 133) = 456 * k + 438 ∧
    a (140 * k + 134) = 456 * k + 441 ∧
    a (140 * k + 135) = 456 * k + 438 ∧
    a (140 * k + 136) = 456 * k + 439 ∧
    a (140 * k + 137) = 456 * k + 446 ∧
    a (140 * k + 138) = 456 * k + 452 ∧
    a (140 * k + 139) = 456 * k + 453 ∧
    a (140 * k + 140) = 456 * k + 454 ∧
    a (140 * k + 141) = 456 * k + 459 ∧
    a (140 * k + 142) = 456 * k + 464 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 + X ^ 12 - X ^ 9 - 2 * X ^ 7 - X ^ 5 + X ^ 2 + 1) =
      -2 * X ^ 16 + X ^ 14 + 3 * X ^ 13 + 7 * X ^ 12 + 15 * X ^ 11 + 21 * X ^ 10 + 29 * X ^ 9 + 29 * X ^ 8 + 28 * X ^ 7 + 29 * X ^ 6 + 25 * X ^ 5 + 19 * X ^ 4 + 13 * X ^ 3 + 7 * X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 16 < n → (a n : ℤ) = -a (n - 2) + a (n - 5) + 2 * a (n - 7) + a (n - 9) - a (n - 12) - a (n - 14) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a310050

theorem OMA.solution : type_of% @OMA.S_oeis_a310050.main :=
  OMA.S_oeis_a310050.conjecture
