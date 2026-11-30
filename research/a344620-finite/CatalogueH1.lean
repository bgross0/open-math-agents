import OMAReductions.R_oeis_a344620_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring


namespace A344620Finite

-- A fuel-bounded version of Mathlib's quadratic reciprocity evaluator.
-- Returning zero on exhausted fuel cannot certify a residue.
def jac : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, a, b =>
    if a = 0 then 0
    else if a = 1 then 1
    else if a % 2 = 0 then
      if b % 8 = 3 ∨ b % 8 = 5 then -jac k (a/2) b else jac k (a/2) b
    else if a % 4 = 3 ∧ b % 4 = 3 then -jac k (b%a) a else jac k (b%a) a

theorem jac_correct (k a b : ℕ) (hb : b % 2 = 1) (hb1 : 1 < b)
    (hn : jac k a b ≠ 0) : jac k a b = jacobiSym a b := by
  induction k generalizing a b with
  | zero => simp [jac] at hn
  | succ k ih =>
    unfold jac at hn ⊢
    split_ifs at hn ⊢ with ha0 ha1 ha2 hs hs
    · contradiction
    · simp [ha1]
    · have h := ih (a/2) b hb hb1 (neg_ne_zero.mp hn)
      rw [h]
      have he := jacobiSym.even_odd (a := (a : ℤ)) (b := b) (by exact_mod_cast ha2) hb
      simpa [hs] using he
    · have h := ih (a/2) b hb hb1 hn
      rw [h]
      have he := jacobiSym.even_odd (a := (a : ℤ)) (b := b) (by exact_mod_cast ha2) hb
      simpa [hs] using he
    · have h := ih (b%a) a (by omega) (by omega) (neg_ne_zero.mp hn)
      rw [h]
      have he := jacobiSym.quadratic_reciprocity_if (a := a) (b := b) (by omega) hb
      rw [jacobiSym.mod_left (b : ℤ) a] at he
      simpa [hs] using he
    · have h := ih (b%a) a (by omega) (by omega) hn
      rw [h]
      have he := jacobiSym.quadratic_reciprocity_if (a := a) (b := b) (by omega) hb
      rw [jacobiSym.mod_left (b : ℤ) a] at he
      simpa [hs] using he

def tableCheck (n bits : ℕ) : Bool := (List.range (4*n)).all fun r =>
  !(bits.testBit r) || decide (r=1) || (decide (r%2=1) && decide (jac 32 n r=1))

theorem table_sound (n bits : ℕ) (hn : 0 < n) (hc : tableCheck n bits = true)
    (p : ℕ) (hp : Odd p) (hb : bits.testBit (p % (4*n)) = true) : jacobiSym (n : ℤ) p = 1 := by
  rw [jacobiSym.mod_right' n hp]
  have hr := List.all_eq_true.mp hc (p % (4*n)) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr
  rcases hr with h1 | ⟨ho,hj⟩
  · simp [h1]
  · by_cases h1 : p % (4*n) = 1
    · simp [h1]
    · have hgt : 1 < p % (4*n) := by omega
      exact (jac_correct 32 n (p % (4*n)) ho hgt (by omega)).symm.trans hj

def mask_3 : ℕ := 2050
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_3 : tableCheck 3 mask_3 = true := by decide +kernel

def mask_4 : ℕ := 43690
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_4 : tableCheck 4 mask_4 = true := by decide +kernel

def mask_5 : ℕ := 526850
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_5 : tableCheck 5 mask_5 = true := by decide +kernel

def mask_6 : ℕ := 8912930
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_6 : tableCheck 6 mask_6 = true := by decide +kernel

def mask_8 : ℕ := 2189591170
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_8 : tableCheck 8 mask_8 = true := by decide +kernel

def mask_10 : ℕ := 689476477450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_10 : tableCheck 10 mask_10 = true := by decide +kernel

def mask_12 : ℕ := 140909329000450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_12 : tableCheck 12 mask_12 = true := by decide +kernel

def mask_14 : ℕ := 38465316967164450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_14 : tableCheck 14 mask_14 = true := by decide +kernel

def mask_15 : ℕ := 586039697604741250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_15 : tableCheck 15 mask_15 = true := by decide +kernel

def mask_16 : ℕ := 12297829382473034410
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_16 : tableCheck 16 mask_16 = true := by decide +kernel

def mask_17 : ℕ := 148196161864774230530
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_17 : tableCheck 17 mask_17 = true := by decide +kernel

def mask_18 : ℕ := 2398113464267915264130
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_18 : tableCheck 18 mask_18 = true := by decide +kernel

def mask_20 : ℕ := 607417273980370865883650
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_20 : tableCheck 20 mask_20 = true := by decide +kernel

def mask_22 : ℕ := 196488384299432086515753610
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_22 : tableCheck 22 mask_22 = true := by decide +kernel

def mask_24 : ℕ := 42090124404930260622375387170
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_24 : tableCheck 24 mask_24 = true := by decide +kernel

def mask_26 : ℕ := 10824753825511796458403037579810
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_26 : tableCheck 26 mask_26 = true := by decide +kernel

def mask_28 : ℕ := 3255336850461613311676611738206730
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_28 : tableCheck 28 mask_28 = true := by decide +kernel

def mask_30 : ℕ := 675173529877912933677853173789368450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_30 : tableCheck 30 mask_30 = true := by decide +kernel

def mask_32 : ℕ := 173477285096949020589171368494626931330
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_32 : tableCheck 32 mask_32 = true := by decide +kernel

def mask_34 : ℕ := 57382775996257913796913969754424570055210
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_34 : tableCheck 34 mask_34 = true := by decide +kernel

def mask_35 : ℕ := 699804149413970544551596713745388965339650
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_35 : tableCheck 35 mask_35 = true := by decide +kernel

def mask_36 : ℕ := 12035322805556209314479593988413401447671970
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_36 : tableCheck 36 mask_36 = true := by decide +kernel

def mask_37 : ℕ := 226666351469607423029571288028134646420081290
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_37 : tableCheck 37 mask_37 = true := by decide +kernel

def mask_48 : ℕ := 3142383042134968392152226695378685263250263409316549634050
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_48 : tableCheck 48 mask_48 = true := by decide +kernel

def mask_50 : ℕ := 819174228933260460815028078950040608163406076217193226437250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_50 : tableCheck 50 mask_50 = true := by decide +kernel

def mask_63 : ℕ := 3618516824741073277226772758308894211751100782338392532682120635262037393410
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_63 : tableCheck 63 mask_63 = true := by decide +kernel

def mask_65 : ℕ := 944429231521910230663148619614379344544172554246147858456659190451156505592450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_65 : tableCheck 65 mask_65 = true := by decide +kernel

def mask_80 : ℕ := 1073213427627905945602190769277761277522766495103929153228523349384771201418620960617597764110850
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_80 : tableCheck 80 mask_80 = true := by decide +kernel

def mask_82 : ℕ := 343160797111314485079334711201131560607441375365290984021710412243613471150116171897201954474437130
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_82 : tableCheck 82 mask_82 = true := by decide +kernel

def mask_99 : ℕ := 86999942325517638004539140963575781099609883748993749776277862966151126983953601403651502098002681667818358885665210530
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_99 : tableCheck 99 mask_99 = true := by decide +kernel

def mask_101 : ℕ := 22035282631206535543082664462080372651371184917197474771710263785719738996089748758786690950744167877567510805594392633890
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_101 : tableCheck 101 mask_101 = true := by decide +kernel

def mask_120 : ℕ := 1585673785679999498041940084773317475331348769153085211243701986999086599945845828575750560549420037466017515900149425666006410126345162738770050
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_120 : tableCheck 120 mask_120 = true := by decide +kernel

def mask_122 : ℕ := 401559702354371002266618695613830582912551311262955991906383496171069864667124831327136501020369569615139078865610326382651089588901316810632104450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_122 : tableCheck 122 mask_122 = true := by decide +kernel

def mask_143 : ℕ := 7759746330102411656569839282926300018482986051833853155040705780768652146151576745477359949746856739304531867010127606706668986016781686853530191841159755302121103811445250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_143 : tableCheck 143 mask_143 = true := by decide +kernel

def mask_145 : ℕ := 2481063310989839725227197755011372801356740073119222886770244537284845280920197397712305528961847072663552961482675290356372875154354943114604423033188865945327076920845795850
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_145 : tableCheck 145 mask_145 = true := by decide +kernel

def mask_168 : ℕ := 9809914283716018638573102014211465790541375292407703622308903290747478542508375139942767064679308857174186460525663868845779472651042139403647204304888868082298177601159948367841830975761036371902998530
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_168 : tableCheck 168 mask_168 = true := by decide +kernel

def mask_170 : ℕ := 2560279497584968419571729635375176412403748039361271057068450918689855807945071107358379596289952996829290190039362593275921161089345995269004041164180417501923462493458058588974766189076176998710292523650
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_170 : tableCheck 170 mask_170 = true := by decide +kernel

def mask_195 : ℕ := 3179617701280966228002145092598858509395015913744221983258475448674821292994326252088539333284645419250844588154715583028614550992019355276486516519520717593084666613517829744909465398403958150236876711936493749430636021144595871694850
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_195 : tableCheck 195 mask_195 = true := by decide +kernel

def mask_197 : ℕ := 829917422274928510259378195869564821882321693267273229569569249571825372032818772191360643285582268361793954214346572817373639198022269593538081578252217985747165276227604993539599820702185210190740081589314001153521975759407456560120450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_197 : tableCheck 197 mask_197 = true := by decide +kernel

def mask_224 : ℕ := 282010756304974692612665227492926175911234075504130469541397684053417072019670691543143356524230571328851310312280706519747859668385525837048918192388636337234969355162765834726220680142628874687944590721278283223900291380449840389656498777490537443828371744382374652450
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_224 : tableCheck 224 mask_224 = true := by decide +kernel

def mask_226 : ℕ := 90078672663146386295921429106268815750997804560883879880321780311855544547636230446746180660693841290116731926482143472011177918482370566498363655976386387160808610965138456430716242965035165388345234747529028777940580198164124048376001628987641304171987525434521097372330
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_226 : tableCheck 226 mask_226 = true := by decide +kernel

def mask_255 : ℕ := 5617792412078531833062097300577888173553741366147119595569128950744608583460131317714253118694122189631058569432942387152244014690283349955103670200499410294904111378958244432403155184310327653405788233887981195959024376653442173482869504298949534733372012833536482367764192629413868883953289348099235381250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_255 : tableCheck 255 mask_255 = true := by decide +kernel

def mask_257 : ℕ := 1445639388034792930893499926811954857798573845899015483845610777367314002010864522715658889847991182375127985428965266722308608437169005154088948630796312207919734411901926079270351115359888369692893366804362648660987270011115476619222944996730817566271691837587096167125043227291255355785016942083039272544770
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_257 : tableCheck 257 mask_257 = true := by decide +kernel

def mask_288 : ℕ := 31064548406683313706030250451748168174857590922540144723414777135460048075924533805494114562456144816400722955991563028180776565358035916370638324210388040614988182333429613828892653636480697091463557191668227828569018560399908381312152116237800284351974157964439193989056450040692611202159804708846560753796489824015140071224684030097112986419330
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_288 : tableCheck 288 mask_288 = true := by decide +kernel

def mask_290 : ℕ := 7870359072829548104934085339123048007076376027308830962888033621687790945112089473093727945845713809291044329353227675624271589010722481990936994738414745820201868469670280037120049373848410153178475563234954300263694930001601243441981207566664313033511712145105680396072041547084511284227293993015513425504279296767447213807031463143960564923509250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_290 : tableCheck 290 mask_290 = true := by decide +kernel

def mask_323 : ℕ := 43507771421368026573199605172593630349463932157093241902264390386503498088278548893727676388218741599868026246847144658458550743267010357879752398709927461970409132063589538393284286332490391567334071287196140075698410444584920125617067748767625202920739936555002530542991375715033726111453343123757406136531866648206379585250233123410716618051499628102344124476000132043900955108659202690
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_323 : tableCheck 323 mask_323 = true := by decide +kernel

def mask_325 : ℕ := 13684685108640487859729697021604236048347510231790117555511834991547436494205185353014656674333917439373021847041564653889412071687365201753675308466291415920342918343727552342679623014579311998875827302117395181860555268386706518898587806219470855630258956299744542445513927736176888550404983313498671021246925371387979962175190756554576993119357135058797104346329017732968202715164789834250
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem table_325 : tableCheck 325 mask_325 = true := by decide +kernel

def fastPass (p : ℕ) : ℕ → Bool
  | 2 => mask_4.testBit (p % 16) && mask_3.testBit (p % 12) && mask_5.testBit (p % 20)
  | 3 => mask_6.testBit (p % 24) && mask_8.testBit (p % 32) && mask_10.testBit (p % 40)
  | 4 => mask_8.testBit (p % 32) && mask_15.testBit (p % 60) && mask_17.testBit (p % 68)
  | 5 => mask_10.testBit (p % 40) && mask_24.testBit (p % 96) && mask_26.testBit (p % 104)
  | 6 => mask_12.testBit (p % 48) && mask_35.testBit (p % 140) && mask_37.testBit (p % 148)
  | 7 => mask_14.testBit (p % 56) && mask_48.testBit (p % 192) && mask_50.testBit (p % 200)
  | 8 => mask_16.testBit (p % 64) && mask_63.testBit (p % 252) && mask_65.testBit (p % 260)
  | 9 => mask_18.testBit (p % 72) && mask_80.testBit (p % 320) && mask_82.testBit (p % 328)
  | 10 => mask_20.testBit (p % 80) && mask_99.testBit (p % 396) && mask_101.testBit (p % 404)
  | 11 => mask_22.testBit (p % 88) && mask_120.testBit (p % 480) && mask_122.testBit (p % 488)
  | 12 => mask_24.testBit (p % 96) && mask_143.testBit (p % 572) && mask_145.testBit (p % 580)
  | 13 => mask_26.testBit (p % 104) && mask_168.testBit (p % 672) && mask_170.testBit (p % 680)
  | 14 => mask_28.testBit (p % 112) && mask_195.testBit (p % 780) && mask_197.testBit (p % 788)
  | 15 => mask_30.testBit (p % 120) && mask_224.testBit (p % 896) && mask_226.testBit (p % 904)
  | 16 => mask_32.testBit (p % 128) && mask_255.testBit (p % 1020) && mask_257.testBit (p % 1028)
  | 17 => mask_34.testBit (p % 136) && mask_288.testBit (p % 1152) && mask_290.testBit (p % 1160)
  | 18 => mask_36.testBit (p % 144) && mask_323.testBit (p % 1292) && mask_325.testBit (p % 1300)
  | a => decide (jac 32 (2*a) p = 1) && decide (jac 32 (a^2-1) p = 1) &&
    decide (jac 32 (a^2+1) p = 1)

theorem fastPass_sound (p a : ℕ) (hp : Odd p) (hgt : 1 < p) (h : fastPass p a = true) :
    jacobiSym (2*a : ℕ) p = 1 ∧ jacobiSym (a^2-1 : ℕ) p = 1 ∧ jacobiSym (a^2+1 : ℕ) p = 1 := by
  unfold fastPass at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 4 mask_4 (by decide) table_4 p hp h.1.1, table_sound 3 mask_3 (by decide) table_3 p hp h.1.2, table_sound 5 mask_5 (by decide) table_5 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 6 mask_6 (by decide) table_6 p hp h.1.1, table_sound 8 mask_8 (by decide) table_8 p hp h.1.2, table_sound 10 mask_10 (by decide) table_10 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 8 mask_8 (by decide) table_8 p hp h.1.1, table_sound 15 mask_15 (by decide) table_15 p hp h.1.2, table_sound 17 mask_17 (by decide) table_17 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 10 mask_10 (by decide) table_10 p hp h.1.1, table_sound 24 mask_24 (by decide) table_24 p hp h.1.2, table_sound 26 mask_26 (by decide) table_26 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 12 mask_12 (by decide) table_12 p hp h.1.1, table_sound 35 mask_35 (by decide) table_35 p hp h.1.2, table_sound 37 mask_37 (by decide) table_37 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 14 mask_14 (by decide) table_14 p hp h.1.1, table_sound 48 mask_48 (by decide) table_48 p hp h.1.2, table_sound 50 mask_50 (by decide) table_50 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 16 mask_16 (by decide) table_16 p hp h.1.1, table_sound 63 mask_63 (by decide) table_63 p hp h.1.2, table_sound 65 mask_65 (by decide) table_65 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 18 mask_18 (by decide) table_18 p hp h.1.1, table_sound 80 mask_80 (by decide) table_80 p hp h.1.2, table_sound 82 mask_82 (by decide) table_82 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 20 mask_20 (by decide) table_20 p hp h.1.1, table_sound 99 mask_99 (by decide) table_99 p hp h.1.2, table_sound 101 mask_101 (by decide) table_101 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 22 mask_22 (by decide) table_22 p hp h.1.1, table_sound 120 mask_120 (by decide) table_120 p hp h.1.2, table_sound 122 mask_122 (by decide) table_122 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 24 mask_24 (by decide) table_24 p hp h.1.1, table_sound 143 mask_143 (by decide) table_143 p hp h.1.2, table_sound 145 mask_145 (by decide) table_145 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 26 mask_26 (by decide) table_26 p hp h.1.1, table_sound 168 mask_168 (by decide) table_168 p hp h.1.2, table_sound 170 mask_170 (by decide) table_170 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 28 mask_28 (by decide) table_28 p hp h.1.1, table_sound 195 mask_195 (by decide) table_195 p hp h.1.2, table_sound 197 mask_197 (by decide) table_197 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 30 mask_30 (by decide) table_30 p hp h.1.1, table_sound 224 mask_224 (by decide) table_224 p hp h.1.2, table_sound 226 mask_226 (by decide) table_226 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 32 mask_32 (by decide) table_32 p hp h.1.1, table_sound 255 mask_255 (by decide) table_255 p hp h.1.2, table_sound 257 mask_257 (by decide) table_257 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 34 mask_34 (by decide) table_34 p hp h.1.1, table_sound 288 mask_288 (by decide) table_288 p hp h.1.2, table_sound 290 mask_290 (by decide) table_290 p hp h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨table_sound 36 mask_36 (by decide) table_36 p hp h.1.1, table_sound 323 mask_323 (by decide) table_323 p hp h.1.2, table_sound 325 mask_325 (by decide) table_325 p hp h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ho : p%2=1 := Nat.odd_iff.mp hp
    exact ⟨(jac_correct 32 (2*a) p ho hgt (by omega)).symm.trans h.1.1,
      (jac_correct 32 (a^2-1) p ho hgt (by omega)).symm.trans h.1.2,
      (jac_correct 32 (a^2+1) p ho hgt (by omega)).symm.trans h.2⟩

abbrev passes (p a : ℕ) : Prop := 2 ≤ a ∧ a^2+1 < p ∧ fastPass p a = true
def block (b : ℕ) : Prop :=
  ∀ i : Fin 1000, let p := 2*(1000*b+i.val)+1
    828 < p → p.Prime → ∃ a : Fin 79, passes p a.val

def small : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,151]

def blockCheck (b : ℕ) : Bool := (List.range 1000).all fun i =>
  let p := 2*(1000*b+i)+1
  p ≤ 828 || small.any (fun q => p % q == 0) ||
    (List.range 77).any (fun j => decide (passes p (j+2)))

theorem block_sound (b : ℕ) (hc : blockCheck b = true) : block b := by
  intro i
  dsimp only
  intro hlo hp
  have h := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  rcases h with (h | ⟨q, hq, hdiv⟩) | ⟨j, hj, ha⟩
  · omega
  · have hqbound : 1 < q ∧ q ≤ 151 := by
      simp [small] at hq
      omega
    have hd := (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hdiv))
    omega
  · exact ⟨⟨j+2, by have := List.mem_range.mp hj; omega⟩, ha⟩


def certCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, p, code =>
    if p ≤ 828 || small.any (fun q => p % q == 0) then certCheck k (p+2) code
    else decide (passes p (code % 79)) && certCheck k (p+2) (code/79)

theorem screen_false (p : ℕ) (hlo : 828 < p) (hp : p.Prime) :
    (p ≤ 828 || small.any (fun q => p % q == 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨q,hq,hd⟩
  · omega
  · have hqbound : 1 < q ∧ q ≤ 151 := by simp [small] at hq; omega
    have := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hd)
    omega

theorem cert_sound (k p code : ℕ) (hc : certCheck k p code = true) :
    ∀ i : ℕ, i < k → 828 < p+2*i → (p+2*i).Prime →
      ∃ a : Fin 79, passes (p+2*i) a.val := by
  induction k generalizing p code with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi hlo hp
    cases i with
    | zero =>
      simp only [mul_zero, add_zero] at hlo hp ⊢
      simp only [certCheck, screen_false p hlo hp, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨⟨code%79, Nat.mod_lt _ (by decide)⟩, hc.1⟩
    | succ i =>
      have htail : ∃ c, certCheck k (p+2) c = true := by
        simp only [certCheck] at hc
        split_ifs at hc with h
        · exact ⟨code,hc⟩
        · simp only [Bool.and_eq_true] at hc
          exact ⟨code/79,hc.2⟩
      obtain ⟨c,hc⟩ := htail
      have he : p+2*i.succ = (p+2)+2*i := by omega
      rw [he] at hlo hp ⊢
      exact ih (p+2) c hc i (by omega) hlo hp

theorem cert_block (b code : ℕ) (hc : certCheck 1000 (2000*b+1) code = true) : block b := by
  intro i
  dsimp only
  have he : 2*(1000*b+i.val)+1 = 2000*b+1+2*i.val := by omega
  rw [he]
  exact cert_sound 1000 (2000*b+1) code hc i.val i.isLt

/-- Stronger than the finite hypothesis in the pending A344620 R1 reduction:
all witnesses can be chosen with parameter at most 78. -/
theorem finite_from_blocks (allBlocks : ∀ b : ℕ, b < 500 → block b) (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) :
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
      jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 := by
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let b := p / 2000
  let i := (p/2) % 1000
  have hb : b < 500 := by dsimp [b]; omega
  have hi : i < 1000 := Nat.mod_lt _ (by decide)
  have he : 2*(1000*b+i)+1=p := by dsimp [b,i]; omega
  have hc := allBlocks b hb ⟨i,hi⟩
  dsimp only at hc
  rw [he] at hc
  obtain ⟨a, ha, hbound, hfast⟩ := hc hlo hp
  obtain ⟨h1,h2,h3⟩ := fastPass_sound p a.val (Nat.odd_iff.mpr ho) (by omega) hfast
  have hab : a.val ≤ 78 := by have := a.isLt; omega
  refine ⟨a.val, Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, hab, ?_⟩
  rw [h1,h2,h3]
  norm_num
end A344620Finite

namespace A344620Bits

/-- Repeat a width-w bit pattern 2^k times. Kernel arithmetic operates on whole masks. -/
def tile (w bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | k+1 => tile w bits k ||| (tile w bits k <<< (w * 2^k))

theorem tile_testBit (w bits k : ℕ) (hb : bits < 2^w) (i : ℕ) :
    (tile w bits k).testBit i = (decide (i < w * 2^k) && bits.testBit (i % w)) := by
  induction k generalizing i with
  | zero =>
    simp only [tile, pow_zero, mul_one]
    by_cases hi : i < w
    · simp [hi, Nat.mod_eq_of_lt hi]
    · have hh : bits < 2^i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
      simp [hi, Nat.testBit_lt_two_pow hh]
  | succ k ih =>
    have he : w * 2^(k+1) = w * 2^k + w * 2^k := by ring
    simp only [tile, Nat.testBit_or, Nat.testBit_shiftLeft, ih, he]
    by_cases hi : i < w * 2^k
    · have hge : ¬ i ≥ w * 2^k := by omega
      have hlt : i < w * 2^k + w * 2^k := by omega
      simp [hi, hge, hlt]
    · have hge : i ≥ w * 2^k := by omega
      have hmod : (i - w * 2^k) % w = i % w := by
        have h := congrArg (fun x => x % w) (Nat.sub_add_cancel hge)
        simpa [Nat.add_mod, Nat.mul_mod] using h
      have hlt : i - w * 2^k < w * 2^k ↔ i < w * 2^k + w * 2^k := by omega
      simp [hi, hge, hmod, hlt]

/-- A set bit in an OR of masks comes from one member of the list. -/
theorem bit_fold_or (xs : List ℕ) (i : ℕ) :
    (xs.foldr (· ||| ·) 0).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.testBit_or, ih]

end A344620Bits

namespace A344620Bits
open A344620Finite

abbrev Good (p : ℕ) : Prop :=
  ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
    jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3

structure GoodMask where
  bits : ℕ
  good : ∀ p : ℕ, p.Prime → 828 < p → bits.testBit p = true → Good p

def lowMask : GoodMask := ⟨2^829-1, by
  intro p hp hlo hb
  have h : p < 829 := by simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hb
  omega⟩

def divisorMask (q k : ℕ) (hq : 1 < q) (hsmall : q ≤ 151) : GoodMask :=
  ⟨tile q 1 k, by
    intro p hp hlo hb
    have hpow : 1 < 2^q := Nat.one_lt_pow (by omega) (by decide)
    rw [tile_testBit q 1 k hpow p, Bool.and_eq_true] at hb
    have hr : p % q = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb.2
    have h := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hr)
    omega⟩

theorem symbol_tile (n bits k : ℕ) (hn : 0 < n) (hbits : bits < 2^(4*n))
    (hc : tableCheck n bits = true) (p : ℕ) (hp : Odd p)
    (hb : (tile (4*n) bits k).testBit p = true) : jacobiSym (n : ℤ) p = 1 := by
  rw [tile_testBit (4*n) bits k hbits p, Bool.and_eq_true] at hb
  exact table_sound n bits hn hc p hp hb.2

def maskOfSymbols (a bits : ℕ) (ha2 : 2 ≤ a) (ha78 : a ≤ 78) (hab : a^2+2 ≤ 829)
    (hs : ∀ p : ℕ, Odd p → bits.testBit p = true →
      jacobiSym (2*a : ℕ) p = 1 ∧ jacobiSym (a^2-1 : ℕ) p = 1 ∧ jacobiSym (a^2+1 : ℕ) p = 1) : GoodMask :=
  ⟨bits, by
    intro p hp hlo hb
    obtain ⟨h1,h2,h3⟩ := hs p (hp.odd_of_ne_two (by omega)) hb
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha2, Nat.le_sqrt'.mpr (by omega)⟩, ha78, ?_⟩
    rw [h1,h2,h3]
    norm_num⟩

/-- Each base-158000 digit records an offset below 2000 and a parameter below 79. -/
def sparseMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, code => 2^((code%158000)/79) ||| sparseMask n (code/158000)

def sparseCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, b, code =>
    decide (passes (2000*b+(code%158000)/79) (code%79)) && sparseCheck n b (code/158000)

theorem sparse_sound (n b code i : ℕ) (hc : sparseCheck n b code = true)
    (hb : (sparseMask n code).testBit i = true) : ∃ a : Fin 79, passes (2000*b+i) a.val := by
  induction n generalizing code with
  | zero => simp [sparseMask] at hb
  | succ n ih =>
    simp only [sparseCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [sparseMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at hb
    rcases hb with he | hb
    · subst i
      exact ⟨⟨code%79, Nat.mod_lt _ (by decide)⟩, hc.1⟩
    · exact ih (code/158000) hc.2 hb

structure Chunk where
  block : ℕ
  count : ℕ
  code : ℕ
  valid : sparseCheck count block code = true

theorem good_of_passes (p : ℕ) (hp : p.Prime) (hlo : 828 < p)
    (hw : ∃ a : Fin 79, passes p a.val) : Good p := by
  obtain ⟨a, ha, hbound, hfast⟩ := hw
  obtain ⟨h1,h2,h3⟩ := fastPass_sound p a.val (hp.odd_of_ne_two (by omega)) (by omega) hfast
  have ha78 : a.val ≤ 78 := by have := a.isLt; omega
  refine ⟨a.val, Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, ha78, ?_⟩
  rw [h1,h2,h3]
  norm_num

def chunkMask (c : Chunk) : GoodMask :=
  ⟨sparseMask c.count c.code <<< (2000*c.block), by
    intro p hp hlo hb
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hb
    have hle : 2000*c.block ≤ p := of_decide_eq_true hb.1
    have hw := sparse_sound c.count c.block c.code (p-2000*c.block) c.valid hb.2
    have he : 2000*c.block+(p-2000*c.block) = p := by omega
    rw [he] at hw
    exact good_of_passes p hp hlo hw⟩

def unionMasks (masks : List GoodMask) : GoodMask :=
  ⟨(masks.map GoodMask.bits).foldr (· ||| ·) 0, by
    intro p hp hlo hb
    obtain ⟨bits,hm,hbit⟩ := (bit_fold_or (masks.map GoodMask.bits) p).mp hb
    obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
    rw [← he] at hbit
    exact m.good p hp hlo hbit⟩

theorem finite_of_coverage (masks : List GoodMask)
    (hc : (unionMasks masks).bits &&& (2^1000001-1) = 2^1000001-1)
    (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) : Good p := by
  have h := congrArg (fun n : ℕ => n.testBit p) hc
  have hlt : p < 1000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hlt, decide_true,
    Bool.and_true] at h
  exact (unionMasks masks).good p hp hlo h

end A344620Bits

namespace A344620Bits
open A344620Finite

private def wide_3 : ℕ := tile 12 mask_3 17
private theorem wide_3_sound (p : ℕ) (hp : Odd p)
    (hb : wide_3.testBit p = true) : jacobiSym (3 : ℤ) p = 1 :=
  symbol_tile 3 mask_3 17 (by decide) (by decide +kernel) table_3 p hp hb

private def wide_4 : ℕ := tile 16 mask_4 16
private theorem wide_4_sound (p : ℕ) (hp : Odd p)
    (hb : wide_4.testBit p = true) : jacobiSym (4 : ℤ) p = 1 :=
  symbol_tile 4 mask_4 16 (by decide) (by decide +kernel) table_4 p hp hb

private def wide_5 : ℕ := tile 20 mask_5 16
private theorem wide_5_sound (p : ℕ) (hp : Odd p)
    (hb : wide_5.testBit p = true) : jacobiSym (5 : ℤ) p = 1 :=
  symbol_tile 5 mask_5 16 (by decide) (by decide +kernel) table_5 p hp hb

private def wide_6 : ℕ := tile 24 mask_6 16
private theorem wide_6_sound (p : ℕ) (hp : Odd p)
    (hb : wide_6.testBit p = true) : jacobiSym (6 : ℤ) p = 1 :=
  symbol_tile 6 mask_6 16 (by decide) (by decide +kernel) table_6 p hp hb

private def wide_8 : ℕ := tile 32 mask_8 15
private theorem wide_8_sound (p : ℕ) (hp : Odd p)
    (hb : wide_8.testBit p = true) : jacobiSym (8 : ℤ) p = 1 :=
  symbol_tile 8 mask_8 15 (by decide) (by decide +kernel) table_8 p hp hb

private def wide_10 : ℕ := tile 40 mask_10 15
private theorem wide_10_sound (p : ℕ) (hp : Odd p)
    (hb : wide_10.testBit p = true) : jacobiSym (10 : ℤ) p = 1 :=
  symbol_tile 10 mask_10 15 (by decide) (by decide +kernel) table_10 p hp hb

private def wide_12 : ℕ := tile 48 mask_12 15
private theorem wide_12_sound (p : ℕ) (hp : Odd p)
    (hb : wide_12.testBit p = true) : jacobiSym (12 : ℤ) p = 1 :=
  symbol_tile 12 mask_12 15 (by decide) (by decide +kernel) table_12 p hp hb

private def wide_14 : ℕ := tile 56 mask_14 15
private theorem wide_14_sound (p : ℕ) (hp : Odd p)
    (hb : wide_14.testBit p = true) : jacobiSym (14 : ℤ) p = 1 :=
  symbol_tile 14 mask_14 15 (by decide) (by decide +kernel) table_14 p hp hb

private def wide_15 : ℕ := tile 60 mask_15 15
private theorem wide_15_sound (p : ℕ) (hp : Odd p)
    (hb : wide_15.testBit p = true) : jacobiSym (15 : ℤ) p = 1 :=
  symbol_tile 15 mask_15 15 (by decide) (by decide +kernel) table_15 p hp hb

private def wide_16 : ℕ := tile 64 mask_16 14
private theorem wide_16_sound (p : ℕ) (hp : Odd p)
    (hb : wide_16.testBit p = true) : jacobiSym (16 : ℤ) p = 1 :=
  symbol_tile 16 mask_16 14 (by decide) (by decide +kernel) table_16 p hp hb

private def wide_17 : ℕ := tile 68 mask_17 14
private theorem wide_17_sound (p : ℕ) (hp : Odd p)
    (hb : wide_17.testBit p = true) : jacobiSym (17 : ℤ) p = 1 :=
  symbol_tile 17 mask_17 14 (by decide) (by decide +kernel) table_17 p hp hb

private def wide_18 : ℕ := tile 72 mask_18 14
private theorem wide_18_sound (p : ℕ) (hp : Odd p)
    (hb : wide_18.testBit p = true) : jacobiSym (18 : ℤ) p = 1 :=
  symbol_tile 18 mask_18 14 (by decide) (by decide +kernel) table_18 p hp hb

private def wide_20 : ℕ := tile 80 mask_20 14
private theorem wide_20_sound (p : ℕ) (hp : Odd p)
    (hb : wide_20.testBit p = true) : jacobiSym (20 : ℤ) p = 1 :=
  symbol_tile 20 mask_20 14 (by decide) (by decide +kernel) table_20 p hp hb

private def wide_22 : ℕ := tile 88 mask_22 14
private theorem wide_22_sound (p : ℕ) (hp : Odd p)
    (hb : wide_22.testBit p = true) : jacobiSym (22 : ℤ) p = 1 :=
  symbol_tile 22 mask_22 14 (by decide) (by decide +kernel) table_22 p hp hb

private def wide_24 : ℕ := tile 96 mask_24 14
private theorem wide_24_sound (p : ℕ) (hp : Odd p)
    (hb : wide_24.testBit p = true) : jacobiSym (24 : ℤ) p = 1 :=
  symbol_tile 24 mask_24 14 (by decide) (by decide +kernel) table_24 p hp hb

private def wide_26 : ℕ := tile 104 mask_26 14
private theorem wide_26_sound (p : ℕ) (hp : Odd p)
    (hb : wide_26.testBit p = true) : jacobiSym (26 : ℤ) p = 1 :=
  symbol_tile 26 mask_26 14 (by decide) (by decide +kernel) table_26 p hp hb

private def wide_28 : ℕ := tile 112 mask_28 14
private theorem wide_28_sound (p : ℕ) (hp : Odd p)
    (hb : wide_28.testBit p = true) : jacobiSym (28 : ℤ) p = 1 :=
  symbol_tile 28 mask_28 14 (by decide) (by decide +kernel) table_28 p hp hb

private def wide_30 : ℕ := tile 120 mask_30 14
private theorem wide_30_sound (p : ℕ) (hp : Odd p)
    (hb : wide_30.testBit p = true) : jacobiSym (30 : ℤ) p = 1 :=
  symbol_tile 30 mask_30 14 (by decide) (by decide +kernel) table_30 p hp hb

private def wide_32 : ℕ := tile 128 mask_32 13
private theorem wide_32_sound (p : ℕ) (hp : Odd p)
    (hb : wide_32.testBit p = true) : jacobiSym (32 : ℤ) p = 1 :=
  symbol_tile 32 mask_32 13 (by decide) (by decide +kernel) table_32 p hp hb

private def wide_34 : ℕ := tile 136 mask_34 13
private theorem wide_34_sound (p : ℕ) (hp : Odd p)
    (hb : wide_34.testBit p = true) : jacobiSym (34 : ℤ) p = 1 :=
  symbol_tile 34 mask_34 13 (by decide) (by decide +kernel) table_34 p hp hb

private def wide_35 : ℕ := tile 140 mask_35 13
private theorem wide_35_sound (p : ℕ) (hp : Odd p)
    (hb : wide_35.testBit p = true) : jacobiSym (35 : ℤ) p = 1 :=
  symbol_tile 35 mask_35 13 (by decide) (by decide +kernel) table_35 p hp hb

private def wide_36 : ℕ := tile 144 mask_36 13
private theorem wide_36_sound (p : ℕ) (hp : Odd p)
    (hb : wide_36.testBit p = true) : jacobiSym (36 : ℤ) p = 1 :=
  symbol_tile 36 mask_36 13 (by decide) (by decide +kernel) table_36 p hp hb

private def wide_37 : ℕ := tile 148 mask_37 13
private theorem wide_37_sound (p : ℕ) (hp : Odd p)
    (hb : wide_37.testBit p = true) : jacobiSym (37 : ℤ) p = 1 :=
  symbol_tile 37 mask_37 13 (by decide) (by decide +kernel) table_37 p hp hb

private def wide_48 : ℕ := tile 192 mask_48 13
private theorem wide_48_sound (p : ℕ) (hp : Odd p)
    (hb : wide_48.testBit p = true) : jacobiSym (48 : ℤ) p = 1 :=
  symbol_tile 48 mask_48 13 (by decide) (by decide +kernel) table_48 p hp hb

private def wide_50 : ℕ := tile 200 mask_50 13
private theorem wide_50_sound (p : ℕ) (hp : Odd p)
    (hb : wide_50.testBit p = true) : jacobiSym (50 : ℤ) p = 1 :=
  symbol_tile 50 mask_50 13 (by decide) (by decide +kernel) table_50 p hp hb

private def wide_63 : ℕ := tile 252 mask_63 12
private theorem wide_63_sound (p : ℕ) (hp : Odd p)
    (hb : wide_63.testBit p = true) : jacobiSym (63 : ℤ) p = 1 :=
  symbol_tile 63 mask_63 12 (by decide) (by decide +kernel) table_63 p hp hb

private def wide_65 : ℕ := tile 260 mask_65 12
private theorem wide_65_sound (p : ℕ) (hp : Odd p)
    (hb : wide_65.testBit p = true) : jacobiSym (65 : ℤ) p = 1 :=
  symbol_tile 65 mask_65 12 (by decide) (by decide +kernel) table_65 p hp hb

private def wide_80 : ℕ := tile 320 mask_80 12
private theorem wide_80_sound (p : ℕ) (hp : Odd p)
    (hb : wide_80.testBit p = true) : jacobiSym (80 : ℤ) p = 1 :=
  symbol_tile 80 mask_80 12 (by decide) (by decide +kernel) table_80 p hp hb

private def wide_82 : ℕ := tile 328 mask_82 12
private theorem wide_82_sound (p : ℕ) (hp : Odd p)
    (hb : wide_82.testBit p = true) : jacobiSym (82 : ℤ) p = 1 :=
  symbol_tile 82 mask_82 12 (by decide) (by decide +kernel) table_82 p hp hb

private def wide_99 : ℕ := tile 396 mask_99 12
private theorem wide_99_sound (p : ℕ) (hp : Odd p)
    (hb : wide_99.testBit p = true) : jacobiSym (99 : ℤ) p = 1 :=
  symbol_tile 99 mask_99 12 (by decide) (by decide +kernel) table_99 p hp hb

private def wide_101 : ℕ := tile 404 mask_101 12
private theorem wide_101_sound (p : ℕ) (hp : Odd p)
    (hb : wide_101.testBit p = true) : jacobiSym (101 : ℤ) p = 1 :=
  symbol_tile 101 mask_101 12 (by decide) (by decide +kernel) table_101 p hp hb

private def wide_120 : ℕ := tile 480 mask_120 12
private theorem wide_120_sound (p : ℕ) (hp : Odd p)
    (hb : wide_120.testBit p = true) : jacobiSym (120 : ℤ) p = 1 :=
  symbol_tile 120 mask_120 12 (by decide) (by decide +kernel) table_120 p hp hb

private def wide_122 : ℕ := tile 488 mask_122 12
private theorem wide_122_sound (p : ℕ) (hp : Odd p)
    (hb : wide_122.testBit p = true) : jacobiSym (122 : ℤ) p = 1 :=
  symbol_tile 122 mask_122 12 (by decide) (by decide +kernel) table_122 p hp hb

private def wide_143 : ℕ := tile 572 mask_143 11
private theorem wide_143_sound (p : ℕ) (hp : Odd p)
    (hb : wide_143.testBit p = true) : jacobiSym (143 : ℤ) p = 1 :=
  symbol_tile 143 mask_143 11 (by decide) (by decide +kernel) table_143 p hp hb

private def wide_145 : ℕ := tile 580 mask_145 11
private theorem wide_145_sound (p : ℕ) (hp : Odd p)
    (hb : wide_145.testBit p = true) : jacobiSym (145 : ℤ) p = 1 :=
  symbol_tile 145 mask_145 11 (by decide) (by decide +kernel) table_145 p hp hb

private def wide_168 : ℕ := tile 672 mask_168 11
private theorem wide_168_sound (p : ℕ) (hp : Odd p)
    (hb : wide_168.testBit p = true) : jacobiSym (168 : ℤ) p = 1 :=
  symbol_tile 168 mask_168 11 (by decide) (by decide +kernel) table_168 p hp hb

private def wide_170 : ℕ := tile 680 mask_170 11
private theorem wide_170_sound (p : ℕ) (hp : Odd p)
    (hb : wide_170.testBit p = true) : jacobiSym (170 : ℤ) p = 1 :=
  symbol_tile 170 mask_170 11 (by decide) (by decide +kernel) table_170 p hp hb

private def wide_195 : ℕ := tile 780 mask_195 11
private theorem wide_195_sound (p : ℕ) (hp : Odd p)
    (hb : wide_195.testBit p = true) : jacobiSym (195 : ℤ) p = 1 :=
  symbol_tile 195 mask_195 11 (by decide) (by decide +kernel) table_195 p hp hb

private def wide_197 : ℕ := tile 788 mask_197 11
private theorem wide_197_sound (p : ℕ) (hp : Odd p)
    (hb : wide_197.testBit p = true) : jacobiSym (197 : ℤ) p = 1 :=
  symbol_tile 197 mask_197 11 (by decide) (by decide +kernel) table_197 p hp hb

private def wide_224 : ℕ := tile 896 mask_224 11
private theorem wide_224_sound (p : ℕ) (hp : Odd p)
    (hb : wide_224.testBit p = true) : jacobiSym (224 : ℤ) p = 1 :=
  symbol_tile 224 mask_224 11 (by decide) (by decide +kernel) table_224 p hp hb

private def wide_226 : ℕ := tile 904 mask_226 11
private theorem wide_226_sound (p : ℕ) (hp : Odd p)
    (hb : wide_226.testBit p = true) : jacobiSym (226 : ℤ) p = 1 :=
  symbol_tile 226 mask_226 11 (by decide) (by decide +kernel) table_226 p hp hb

private def wide_255 : ℕ := tile 1020 mask_255 10
private theorem wide_255_sound (p : ℕ) (hp : Odd p)
    (hb : wide_255.testBit p = true) : jacobiSym (255 : ℤ) p = 1 :=
  symbol_tile 255 mask_255 10 (by decide) (by decide +kernel) table_255 p hp hb

private def wide_257 : ℕ := tile 1028 mask_257 10
private theorem wide_257_sound (p : ℕ) (hp : Odd p)
    (hb : wide_257.testBit p = true) : jacobiSym (257 : ℤ) p = 1 :=
  symbol_tile 257 mask_257 10 (by decide) (by decide +kernel) table_257 p hp hb

private def wide_288 : ℕ := tile 1152 mask_288 10
private theorem wide_288_sound (p : ℕ) (hp : Odd p)
    (hb : wide_288.testBit p = true) : jacobiSym (288 : ℤ) p = 1 :=
  symbol_tile 288 mask_288 10 (by decide) (by decide +kernel) table_288 p hp hb

private def wide_290 : ℕ := tile 1160 mask_290 10
private theorem wide_290_sound (p : ℕ) (hp : Odd p)
    (hb : wide_290.testBit p = true) : jacobiSym (290 : ℤ) p = 1 :=
  symbol_tile 290 mask_290 10 (by decide) (by decide +kernel) table_290 p hp hb

private def wide_323 : ℕ := tile 1292 mask_323 10
private theorem wide_323_sound (p : ℕ) (hp : Odd p)
    (hb : wide_323.testBit p = true) : jacobiSym (323 : ℤ) p = 1 :=
  symbol_tile 323 mask_323 10 (by decide) (by decide +kernel) table_323 p hp hb

private def wide_325 : ℕ := tile 1300 mask_325 10
private theorem wide_325_sound (p : ℕ) (hp : Odd p)
    (hb : wide_325.testBit p = true) : jacobiSym (325 : ℤ) p = 1 :=
  symbol_tile 325 mask_325 10 (by decide) (by decide +kernel) table_325 p hp hb

private def common_2 : GoodMask :=
  maskOfSymbols 2 (wide_4 &&& wide_3 &&& wide_5) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_4_sound p hp hb.1.1, wide_3_sound p hp hb.1.2, wide_5_sound p hp hb.2⟩)

private def common_3 : GoodMask :=
  maskOfSymbols 3 (wide_6 &&& wide_8 &&& wide_10) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_6_sound p hp hb.1.1, wide_8_sound p hp hb.1.2, wide_10_sound p hp hb.2⟩)

private def common_4 : GoodMask :=
  maskOfSymbols 4 (wide_8 &&& wide_15 &&& wide_17) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_8_sound p hp hb.1.1, wide_15_sound p hp hb.1.2, wide_17_sound p hp hb.2⟩)

private def common_5 : GoodMask :=
  maskOfSymbols 5 (wide_10 &&& wide_24 &&& wide_26) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_10_sound p hp hb.1.1, wide_24_sound p hp hb.1.2, wide_26_sound p hp hb.2⟩)

private def common_6 : GoodMask :=
  maskOfSymbols 6 (wide_12 &&& wide_35 &&& wide_37) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_12_sound p hp hb.1.1, wide_35_sound p hp hb.1.2, wide_37_sound p hp hb.2⟩)

private def common_7 : GoodMask :=
  maskOfSymbols 7 (wide_14 &&& wide_48 &&& wide_50) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_14_sound p hp hb.1.1, wide_48_sound p hp hb.1.2, wide_50_sound p hp hb.2⟩)

private def common_8 : GoodMask :=
  maskOfSymbols 8 (wide_16 &&& wide_63 &&& wide_65) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_16_sound p hp hb.1.1, wide_63_sound p hp hb.1.2, wide_65_sound p hp hb.2⟩)

private def common_9 : GoodMask :=
  maskOfSymbols 9 (wide_18 &&& wide_80 &&& wide_82) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_18_sound p hp hb.1.1, wide_80_sound p hp hb.1.2, wide_82_sound p hp hb.2⟩)

private def common_10 : GoodMask :=
  maskOfSymbols 10 (wide_20 &&& wide_99 &&& wide_101) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_20_sound p hp hb.1.1, wide_99_sound p hp hb.1.2, wide_101_sound p hp hb.2⟩)

private def common_11 : GoodMask :=
  maskOfSymbols 11 (wide_22 &&& wide_120 &&& wide_122) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_22_sound p hp hb.1.1, wide_120_sound p hp hb.1.2, wide_122_sound p hp hb.2⟩)

private def common_12 : GoodMask :=
  maskOfSymbols 12 (wide_24 &&& wide_143 &&& wide_145) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_24_sound p hp hb.1.1, wide_143_sound p hp hb.1.2, wide_145_sound p hp hb.2⟩)

private def common_13 : GoodMask :=
  maskOfSymbols 13 (wide_26 &&& wide_168 &&& wide_170) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_26_sound p hp hb.1.1, wide_168_sound p hp hb.1.2, wide_170_sound p hp hb.2⟩)

private def common_14 : GoodMask :=
  maskOfSymbols 14 (wide_28 &&& wide_195 &&& wide_197) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_28_sound p hp hb.1.1, wide_195_sound p hp hb.1.2, wide_197_sound p hp hb.2⟩)

private def common_15 : GoodMask :=
  maskOfSymbols 15 (wide_30 &&& wide_224 &&& wide_226) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_30_sound p hp hb.1.1, wide_224_sound p hp hb.1.2, wide_226_sound p hp hb.2⟩)

private def common_16 : GoodMask :=
  maskOfSymbols 16 (wide_32 &&& wide_255 &&& wide_257) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_32_sound p hp hb.1.1, wide_255_sound p hp hb.1.2, wide_257_sound p hp hb.2⟩)

private def common_17 : GoodMask :=
  maskOfSymbols 17 (wide_34 &&& wide_288 &&& wide_290) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_34_sound p hp hb.1.1, wide_288_sound p hp hb.1.2, wide_290_sound p hp hb.2⟩)

private def common_18 : GoodMask :=
  maskOfSymbols 18 (wide_36 &&& wide_323 &&& wide_325) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_36_sound p hp hb.1.1, wide_323_sound p hp hb.1.2, wide_325_sound p hp hb.2⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_000 : Chunk := ⟨0, 13, 37272739643663885379151583155494119257976208316841482128696472675411, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_001 : Chunk := ⟨1, 22, 2256698793911036205965194819734905256712486622365741102237512867020312476379461867592767366548266615247268666306896, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_002 : Chunk := ⟨2, 20, 86449976809720064897278612191090697641992225034678648719341771664032978779247602577293783878984471118057, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_003 : Chunk := ⟨3, 10, 8519523632993136797705545760279536530022217275966907, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_004 : Chunk := ⟨4, 22, 2151067620981892486812330225583502222388686195835847451906456978367562426500989859496912612012518055728302036128211, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_005 : Chunk := ⟨5, 23, 368413817374773060868455552645462784496415921715746152103769274250863916088699370526833963819237545932211705220107096009, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_006 : Chunk := ⟨6, 23, 349145158757465163956728969070835853950823989272317034530575123589043427771502621112655794055453714912354632281508836578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_007 : Chunk := ⟨7, 18, 3658747537020454414292487889033652153288433519214827735942782842281154551848394468998570713388, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_008 : Chunk := ⟨8, 21, 14640300272175921012822187889176769484092270075400119237499266071533524125786691870148475765559445893333256853, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_009 : Chunk := ⟨9, 20, 93876244038465863866063642587296904967859293515237396734533309852403355530610332183196447156655573167417, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_010 : Chunk := ⟨10, 18, 3542110284403113321456979241860929398621669244583837859502228227992021579206193718469849666486, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_011 : Chunk := ⟨11, 10, 9207667498638014434362240737878036834157250932304586, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_012 : Chunk := ⟨12, 17, 22250824375819913541342250658024155607344828528238673769398935939001446943267709285949227, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_013 : Chunk := ⟨13, 16, 147317084683457275947191968116987586503925513353803162328303509575348783621908150344, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_014 : Chunk := ⟨14, 16, 149884227396451532781322877485482311725362650160924272823890087918587084230905735739, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_015 : Chunk := ⟨15, 20, 88233615425898704800526772074123705757186241201848302613789523895167269014951516986883281519025945785050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_016 : Chunk := ⟨16, 23, 370279615343976334353523184620846688396645263687280039804979918516591000837145336824392365471120012879741853547188272263, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_017 : Chunk := ⟨17, 15, 922839513278280392116656201513592384357804088801589275919233225563287590152062, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_018 : Chunk := ⟨18, 12, 236865594845013959142947548389622103145658335800930038633833931, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_019 : Chunk := ⟨19, 16, 140980825036559364042609753968997438330886244820532238748891533731559824601138370112, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_020 : Chunk := ⟨20, 17, 20345276691377119002638334262538020671073136312823629876379266706251008515570083881441842, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_021 : Chunk := ⟨21, 21, 14580893283868491219041321726679981692010169505280734608709470028240331508434606193280212680688485243891032425, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_022 : Chunk := ⟨22, 23, 368791604092399456142434420009054261780601291418491987073113438495488525653440635112799490259999379095621810635878292207, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_023 : Chunk := ⟨23, 18, 3666254265184669862450252660326310593079896258632542673798531959126574608052662627006199266257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_024 : Chunk := ⟨24, 13, 31879846351735549685888121286585339763567883356841168505824808824261, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_025 : Chunk := ⟨25, 21, 13569700984757383232143661658640935976817496920370341858825711849781022781102064473768346980007622005281988696, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_026 : Chunk := ⟨26, 15, 918090449730309060977109595881931419937595412818094937766490103141860501329632, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_027 : Chunk := ⟨27, 15, 867479898089846077557113735760622495727810663268806227652651247260870160708943, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_028 : Chunk := ⟨28, 20, 92748823097007581765533458039884415642635163578552500045791964823913533706093990256417268225481772956259, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_029 : Chunk := ⟨29, 23, 362880270619084238001760315924856916295719831768631054499533757455202503337441865143593720415440091796781714534202623100, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_030 : Chunk := ⟨30, 11, 1480764855091228488960384241182577720377690908570973972110, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_031 : Chunk := ⟨31, 9, 58703580816267629477213464907372651639088577389, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_032 : Chunk := ⟨32, 23, 367677181987350944521789501460537312707423787055391895803681058156393086043300449134420041841118204810357069021426354110, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_033 : Chunk := ⟨33, 20, 92468001641980536251658199180826671268593743552556161803888637282755751506954181998826064506353527816576, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_034 : Chunk := ⟨34, 15, 920990612441554122772471186343627692680208461891938441813747513519819829637849, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_035 : Chunk := ⟨35, 17, 22632614543900711700055880861493438124047042478512385232440989903187254498156532290238374, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_036 : Chunk := ⟨36, 20, 92747023382167629565791519986746829033840099039333294092195662865993586334664986495517901075994691628801, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_037 : Chunk := ⟨37, 14, 5629692259361150301902878124659164054268584922532579230997329145797293370, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_038 : Chunk := ⟨38, 18, 3564561092577660256546153411209173071162186533692944356517705630534985462796748570026118460630, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_039 : Chunk := ⟨39, 16, 143850532479820050646933538579540217630715681316024160572352130266908190584362958422, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_040 : Chunk := ⟨40, 19, 594213857384936623983118610876285464637472631464075368279118324466403360508665599417309281054690109, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_041 : Chunk := ⟨41, 19, 533019553754698684495600487502205267230091159702292957695636695516642309123333440978539720151700051, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_042 : Chunk := ⟨42, 25, 8947581869781283793714589325969042168343205286519659006580044610089436783557128055963472657273128929983338698677538327542199297364, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_043 : Chunk := ⟨43, 18, 3677574916955463289508618156443309640208080076701351502133684540840673925169117269166887436896, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_044 : Chunk := ⟨44, 22, 2303573308071942831676236398028195673329085038557966139191539572753853639820317031672872908335148621199123582686321, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_045 : Chunk := ⟨45, 19, 585244304643188285032126443525752696347044150173598383265083157257690994484502547550843562040537312, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_046 : Chunk := ⟨46, 20, 88516285423112236107734017611562253147936725349619855643481944470534504822383274591838091630474275933264, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_047 : Chunk := ⟨47, 18, 3621043158804814335212258541064257284310214816729741595087110282236201207008005058316660734697, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_048 : Chunk := ⟨48, 25, 8919520012509917740487982558013534421817646027951537680580960077320204812961419454974002363214040725625211458455800434602377027211, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_049 : Chunk := ⟨49, 18, 3564557398807378495857891422406591692754587311698450122513270248238475670720126245374105540743, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_050 : Chunk := ⟨50, 12, 228397079081892329807633402850979881021330764510230039371442333, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_051 : Chunk := ⟨51, 15, 891316712292900663449512137766744958827006862019230616912700551747220263086006, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_052 : Chunk := ⟨52, 25, 8928655350464848433982486209599212788593446480053335514312925096502998092457020860536542617464440144208421450573967519466411916628, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_053 : Chunk := ⟨53, 28, 32443191577156381747181332490454819154997487756926353327731453092305807820911477196327254399059469074224554007772788810958873925091005776152378894, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_054 : Chunk := ⟨54, 24, 53582455426461337307823922798442285335453802964759930683402876890450585682125273816498508085083382684822768076108119522765535, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_055 : Chunk := ⟨55, 22, 2315320917615190171706322623386120653556049571051654411785201976130616929967735139570785626315953203840462755012209, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_056 : Chunk := ⟨56, 19, 588226335755685974058593005665394763551612132751028385426789305197493611622285053882185946201671101, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_057 : Chunk := ⟨57, 12, 241229980918646979496899485228217354385994289071305857177663742, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_058 : Chunk := ⟨58, 15, 943830345116800214509629328077245815913877834617225979408119627239489439522257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_059 : Chunk := ⟨59, 18, 3711464751941368624506203050028344294194235149657151569076436463895410585704931671104455910950, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_060 : Chunk := ⟨60, 15, 781570612315285466732245440071907134351027554646011635859707607881442717195737, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_061 : Chunk := ⟨61, 20, 87294830003847999933680879045749567703753955058142897008773773865318630129440431191543152450128586778159, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_062 : Chunk := ⟨62, 19, 588207289734423340984798831608942144255907330581016398340036106572470990017207784467900990317856098, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_063 : Chunk := ⟨63, 11, 1347490862236771297447261298451786596065509526299089122297, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_064 : Chunk := ⟨64, 26, 1428296337909797605107646882696231082122893460782863490787289212598857557300214197669811501508823129828197052411886298353283383966262206, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_065 : Chunk := ⟨65, 29, 5299002946346301276470363094799303741742832554630047540025373394518170310897416979650015007471670563147247471183418522470238918347918559144717612174268, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_066 : Chunk := ⟨66, 19, 562639443876297894282623435494707112820730128677529481316133665823216913349677481552176781603880426, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_067 : Chunk := ⟨67, 20, 93591776073104832814784924760403887676014974578235402963398640896336226310687451373929564618680852705847, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_068 : Chunk := ⟨68, 18, 3338674032587585737923205612864084645762689982469267398777966754772341677807864826002751796998, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_069 : Chunk := ⟨69, 23, 362854644828237542585582938285305329163420463776753602093332491690974266471299605102641929815259169386641912660755012014, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_070 : Chunk := ⟨70, 22, 2195684901330489815417737647523266591555611436847299785860420634855670106249744800654000848506229037676183559524209, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_071 : Chunk := ⟨71, 19, 592959905339333107010837165893625365737980610549733398248882095557855965039063673114967853767296260, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_072 : Chunk := ⟨72, 20, 92275776796153268392502435446481619697120626927789720325847430727001270741333919800424229749460178981737, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_073 : Chunk := ⟨73, 24, 55104496901053525158237825535213501117574086848610285833864015244382026489434633498699940954651061229707525204848651821277688, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_074 : Chunk := ⟨74, 21, 14506069057786777963283464085111624872611970630979271812354475914821851825999464384069751389475205633154839796, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_075 : Chunk := ⟨75, 17, 23443216828345760935869913537707648047416157119173227587604321920710662336189638516682162, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_076 : Chunk := ⟨76, 25, 8410605295712452775002322797459312075235716087542785090554364647029745593826986074442194678744959629322853834703014284424295488103, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_077 : Chunk := ⟨77, 23, 345430311361296120388216525450602450332742540874391946423044317647155798182615565403861051143098740607716786455160850177, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_078 : Chunk := ⟨78, 13, 37501730193427575606640598962463814984003482806510801754973021428576, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_079 : Chunk := ⟨79, 23, 358062657145766783179133544187329167894601781088064189324210448588284446351603125016358712443317735337731629210156472257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_080 : Chunk := ⟨80, 18, 3617300781438166958185576963563642070322326398256961098675006898090246071447402300678910467264, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_081 : Chunk := ⟨81, 14, 5961862444924949255948780368277198423847117430076345506737172752761298274, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_082 : Chunk := ⟨82, 19, 560255783818277609031418958580439959721561297309050029032031675687271828079836242939080175423345686, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_083 : Chunk := ⟨83, 15, 915177574180040687378818348816139797421225683403910999464503735295320275949736, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_084 : Chunk := ⟨84, 18, 3760418164506396121437938155712704427667653235560076444638429810368270509129694064565271025316, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_085 : Chunk := ⟨85, 18, 3666297237970725111289028383402178349629423529132050708999082263857754831341464597690567397692, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_086 : Chunk := ⟨86, 22, 1947231141930244369489784361876642778666675942938673108557517175117642617757070379590280828773580779364832785571890, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_087 : Chunk := ⟨87, 24, 57342904682768401450504816470980561379957534706832374799648775003035565131948743825972313024055248659118706103207324739886574, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_088 : Chunk := ⟨88, 23, 335804196586054743986057477911482626647017521313604695673538636165663186494511217068662586394698164501333607684305347740, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_089 : Chunk := ⟨89, 16, 146861692443445280089728860064880148478589807421257781815748651090399356021977576580, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_090 : Chunk := ⟨90, 16, 145354234156268344681868590074895856575729952883992508020611529952538184688145173593, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_091 : Chunk := ⟨91, 23, 367679483779168983074383182790373205851640648752865406419574905907021278335034915635445239737049086530445132225004518155, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_092 : Chunk := ⟨92, 20, 92096149562207486669301581231324296586524809614749758914613164233120647206815873275051249608010787784847, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_093 : Chunk := ⟨93, 19, 494219131801331369051016285907991090659468005233633749752152812617032480950111442657363384982757082, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_094 : Chunk := ⟨94, 22, 2343511687250214997688759306270713842053387511242794405726933782216224276081737653382557833266444644557235440778761, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_095 : Chunk := ⟨95, 16, 148520891025465666777081294424085941725828985346812016388178633487136841831473575684, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_096 : Chunk := ⟨96, 21, 13466296828561433213326171898569954981447549710336263769739888065456780085853457038761580341681372433158399046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_097 : Chunk := ⟨97, 19, 594138162374426694851849582313153757730657787817869961295712888329697680119703314683893991011603366, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_098 : Chunk := ⟨98, 21, 14462067188505727494805064788730758666714990538378736188953196697653321907754662695851012916547595389619466057, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_099 : Chunk := ⟨99, 16, 148071228633730848330181229670297777653714628058167711985861634072126247810919837686, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_100 : Chunk := ⟨100, 18, 3678004736823197464519988121810797441514358609441546562867810005303836071262287406311064417366, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_101 : Chunk := ⟨101, 18, 3594780692377075810380967242288477200700504848203979873822926412463299780983621147476587560538, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_102 : Chunk := ⟨102, 19, 576922361670010409271367266131132563273480151875222128041187576829109098159605875042177877756645957, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_103 : Chunk := ⟨103, 16, 148370977043643723729446392629539105369002867855878569370474196130526685407328344057, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_104 : Chunk := ⟨104, 14, 5955482815724742363066869317420785309881258568380951873384394421037237788, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_105 : Chunk := ⟨105, 15, 784537559716657388335080017898183556136358485940244208163108479285557961304054, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_106 : Chunk := ⟨106, 26, 1336141818119226642705599681190590615589983954006506161916240311206827753123843542046797276308034498728532848084922762991887383650151741, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_107 : Chunk := ⟨107, 28, 34856488907764344798516986656192602463499447354782719723901420520339615714377275817940049859274501285692056472244535027119598313890810020578278923, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_108 : Chunk := ⟨108, 17, 22800497197104382264848168800378131121881657039071651404844542631902235866209684263809700, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_109 : Chunk := ⟨109, 25, 9161117504734853064901460201085649110232358632633941862430965556377604063559730351007725445478465393705876705009236987603053973681, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_110 : Chunk := ⟨110, 19, 534642427683953758274495863835739580062220070958268343480820850368036417600808464640740356005005046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_111 : Chunk := ⟨111, 15, 879854507838457077025619399124220986971187276351757512805295371976559274129271, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_112 : Chunk := ⟨112, 14, 5085314088074045790083007359179833004709625630176528189410782647096269917, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_113 : Chunk := ⟨113, 22, 2268491985428627070786547317418404624483659263524700312985229270998038662406838671170418639771419887500167502454160, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_114 : Chunk := ⟨114, 20, 89926934980100130383959975810565617058043195726750447436868277264131399769998968337888892937842385330169, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_115 : Chunk := ⟨115, 22, 2280255338884847587325021683987268094768475864301564454422794096678177615151281529863038536801540785665383157012420, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_116 : Chunk := ⟨116, 14, 5810426271855314045591127334966052053005717449722282203017061225679920633, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_117 : Chunk := ⟨117, 19, 530484978397279777206231188340107167048617973999594509138685848605515580105886656883838581313116557, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_118 : Chunk := ⟨118, 17, 22990993922532941023913847336607399298418246347576287878468912009498933070241767662735375, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_119 : Chunk := ⟨119, 15, 750972312799144940323468981111730250126674402386089881445603979062736235359684, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_120 : Chunk := ⟨120, 23, 342529784793887781754784732859855001565199351168202551472574699482379364867869432372644744262329457210700433998986063323, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_121 : Chunk := ⟨121, 23, 362115437093358325102042667820114106207868723712105656082207002512752608060830626676367579487594916678406103327515695691, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_122 : Chunk := ⟨122, 15, 922839168790528198786503330514799606124400218302381196828922716286525085488424, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_123 : Chunk := ⟨123, 17, 22250835250601959387315170582697784739753872481766259557295039038116023198527115287246848, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_124 : Chunk := ⟨124, 16, 133737675108644300403957443389424126463534463107794440773529061643038630573319555686, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_125 : Chunk := ⟨125, 23, 331727919130593228146716552119524485123269638048369876341583685793842552687333898925160515503380133352200542124171887048, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_126 : Chunk := ⟨126, 18, 3591039103295329273632614032879638225030137847321667282321049691886571639221940632598554102022, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_127 : Chunk := ⟨127, 17, 23728611594748356445779260233916466606082447221650065215305141832846170479138850791743486, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_128 : Chunk := ⟨128, 19, 588203930826383046972665341844771703741223261900775055272251047390904098605085649197381930923533265, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_129 : Chunk := ⟨129, 15, 924736993482985406329136027370520330785856500329499844556924296582395780684426, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_130 : Chunk := ⟨130, 20, 81752184925697767925867680939483741134020594361286513346128740617525329409812173063931105870773929245423, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_131 : Chunk := ⟨131, 21, 14193598457250116144342533732465672243530977850622475961988430880226438361324545935789644408032549364802668109, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_132 : Chunk := ⟨132, 28, 35838076422460430226422755651616371585597109660726912116426952684871094762202372663669960408964228361455111224024223559193521121630325681743114578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_133 : Chunk := ⟨133, 22, 2320030400054843379791625316944010170093180034363527585340766200106006296250252108560200492454848752785714260776376, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_134 : Chunk := ⟨134, 19, 582299529975404622901899106370894899425011054260433081599961318058243468796905524825159445918244846, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_135 : Chunk := ⟨135, 19, 576338706069832641945098980088341127391715766500360536357153868333762861214653376387067406559119167, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_136 : Chunk := ⟨136, 20, 92465010170796664172429488675171817303805036243227374523245145581782995837606903524285568894544368855366, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_137 : Chunk := ⟨137, 21, 13748211376710065024555399886090501157058626640488474353600254037431603161701806264615702234338827857240669371, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_138 : Chunk := ⟨138, 25, 9058300598233941485054185417954853604397171137114661283503082275931738410503099006144099948274219259041173379864300863426102558897, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_139 : Chunk := ⟨139, 18, 3519421699978429304475630710298457234656556203752740235288679505650421624529847151356066486005, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_140 : Chunk := ⟨140, 21, 14460759615695427193194034876454121006724229622410505857768975473113686232826850419465911727651833078017594482, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_141 : Chunk := ⟨141, 13, 37539717913211620329114340447907727776590898348336008991224677040113, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_142 : Chunk := ⟨142, 24, 53523125529293439269992203555397321879996246559069364528183636051084188842788290868940142633000906774188761757406053188461370, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_143 : Chunk := ⟨143, 14, 5447929299669496856665848777233325399272176382817080220609334498293580257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_144 : Chunk := ⟨144, 17, 23680796412894489191107554520840436875985827308576912217193684804863561153126735241627840, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_145 : Chunk := ⟨145, 26, 1399102490272422671411892908984042468942795756213118904109421826168168552041802054729406780300325009730285698150037096624165909982632911, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_146 : Chunk := ⟨146, 17, 21775240453192190399624965956382669977658359749443213515830339525183694242663575861252376, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_147 : Chunk := ⟨147, 18, 3561223869129810499473092596905251172928838735055395825559161150129101737015530550397579014054, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_148 : Chunk := ⟨148, 19, 591792587039690657406408613201050166924423724265497896445463763122703096009394493358225357630602901, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_149 : Chunk := ⟨149, 17, 23039120132387561723066214482875225007059888436215016773244350832144600582799763695405048, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_150 : Chunk := ⟨150, 19, 546541817447624153744965246400360368481538116328836986126211358403690102466048659284095245531797429, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_151 : Chunk := ⟨151, 18, 3252161120649076875930387870066921620580246290741612002422692775939964435549013884651946204207, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_152 : Chunk := ⟨152, 17, 22132728058912258693501881753410128403725519890588209389540778145061519335987766064294802, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_153 : Chunk := ⟨153, 16, 132234026893902448811042544191727519291208527237244133697170805285119894391491432531, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_154 : Chunk := ⟨154, 24, 57976198409101622471332418905888607693991242205736752746419228466396564595679473608251761390590460033271854758026420551661270, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_155 : Chunk := ⟨155, 22, 2191006269010556455525109220973408467743353439371933065281991595847122271488187862112588955523506427128599013886152, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_156 : Chunk := ⟨156, 24, 57450048155517446414478032991175456720619975960938400149270425794486399627516560025428639305256925855795336657073992957341796, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_157 : Chunk := ⟨157, 26, 1438533647974414250532037034016169497606821435748149681301524305308528644484018113462956660701896702117029636649594051770094912264273956, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_158 : Chunk := ⟨158, 25, 9058303059474334774453873849784076717140165949337809408409041165772864951336084117823655234571772071459073055779402290531542091262, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_159 : Chunk := ⟨159, 20, 92745844157146782932382247852836688399120695607972840300111525816274046118339001085704233802971854921047, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_160 : Chunk := ⟨160, 16, 139320596599981442289507429201755946177971922897033589049346032574266430840428452127, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_161 : Chunk := ⟨161, 20, 93687073044136290321697948017803281837351422884096232726055956719451705083392317904812869962647482993440, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_162 : Chunk := ⟨162, 25, 9225439363423218295656337686839448650683755487086413893736405752313628367115352441776097559003139306629345966996695756752492477047, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_163 : Chunk := ⟨163, 18, 3677572962530406659653766913926219741954302862447608892000857641711521803074673998549247364028, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_164 : Chunk := ⟨164, 19, 582239010100381436160854596244497461290816893686010417333384913455374992901165655813525607171752007, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_165 : Chunk := ⟨165, 17, 23801763181953240168667756671004970369565008822447394259394273692778313918030763391274158, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_166 : Chunk := ⟨166, 16, 150632574706440940446285867407670311918847947412082202444384120136839189751054049806, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_167 : Chunk := ⟨167, 18, 3696664310885320974159549592001634346917986033717625017391251597888847037795043063718655091268, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_168 : Chunk := ⟨168, 16, 147615791529239444546510377255485513457488442122569907488866108316106162722681190897, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_169 : Chunk := ⟨169, 25, 9132704557759635293021707712619785719268546150856757810995521827566673775880162010742744131917401780264307156164751311090713596153, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_170 : Chunk := ⟨170, 16, 140527262928976071605292499797867222547642734774788226551467314752776048547653237788, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_171 : Chunk := ⟨171, 15, 953365377558861929507630708024669041524866963934873540554204110227015007786210, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_172 : Chunk := ⟨172, 23, 336911853510220630252349565843404665266723913065700659350089643197199212770257088626652407826112716290725411658184635367, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_173 : Chunk := ⟨173, 14, 6003784470267812947012811089968569586374007709527155779185470674457169688, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_174 : Chunk := ⟨174, 26, 1418253109949245286596841067172397198505006429109731419592650554039707571149817892774353348918332517052547829603759826016471032062287364, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_175 : Chunk := ⟨175, 18, 3632341145669714084367236465577288980174196443646676419085663349531587836202670429036607225838, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_176 : Chunk := ⟨176, 21, 14550436122683866144872544451561391494622732065103412336545102643335378676974012339859277665280784817975925164, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_177 : Chunk := ⟨177, 23, 361744648223528966848180871238063656967914051891247191263652085932938714891828457698516121615161926256275317295539642010, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_178 : Chunk := ⟨178, 11, 1396531115784468480344723459521809860476834677871591575166, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_179 : Chunk := ⟨179, 27, 220824207005827773429682030783272981458102484832930855109699321383307058071056930911038541768512004307428999641074191441664969439756939395339, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_180 : Chunk := ⟨180, 23, 363593817227533450100052231222398603991184249006562832614376941982192608787192679346749452468869146679659096717538881687, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_181 : Chunk := ⟨181, 21, 14654493407006271081134245125135608050825886263352391730666992504600536342846313898938488768210971792371232848, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_182 : Chunk := ⟨182, 14, 5992080538965928131595582494601152336877166282925981271643629298755582846, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_183 : Chunk := ⟨183, 22, 2139392611274685089552581411732284651559148839799278887178305747332504400262342531961862849850570151433142707112206, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_184 : Chunk := ⟨184, 23, 354704570444679011514511657318757511235460999843521895027555534954791589299908876772829273189272084142814216692679947167, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_185 : Chunk := ⟨185, 20, 87579175418676191665832368263535652101006422870687431117111921336703119174473741874933931943755127275579, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_186 : Chunk := ⟨186, 14, 4692788019799250441970173526813850643013394987977432683388649141891056576, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_187 : Chunk := ⟨187, 17, 23588035756575501516625384627452140417642493675239049780141829727426089759267433425255860, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_188 : Chunk := ⟨188, 13, 37809096477401263178902487248354114997132065857729298478802413552269, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_189 : Chunk := ⟨189, 19, 584039285870310674801574682925787291781885031992055547045790014989678638719758110475864347541154583, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_190 : Chunk := ⟨190, 25, 8966855906637052930925456278102280951636996016910098891545158698712986938767078779693151729986098322181948094076474228487303465691, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_191 : Chunk := ⟨191, 19, 571530119751280597007429144360210434276452749915942210274885584331588034447155479110352571914985748, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_192 : Chunk := ⟨192, 26, 1438570653375985803516505713365146240760264996816120766274140343724731428400260751675057771000715021438569568618089344986660825214580526, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_193 : Chunk := ⟨193, 20, 93037257630712129943050170220671923540195694074359177247112765574283230573740676209354054910754055029274, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_194 : Chunk := ⟨194, 14, 5913260517000224976513199510200812977735859239997256330140767623670853584, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_195 : Chunk := ⟨195, 19, 587002730315513948652721327446735660728425319467877546683456496444803155344233627773033196994998118, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_196 : Chunk := ⟨196, 25, 8965915063596930554776841593578282858728241846166620137240554092396596447809116477991828774417729201168708412797696453759873683838, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_197 : Chunk := ⟨197, 17, 23347145259878106850051928331269483299181758279173174745368037468600857508457218583513814, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_198 : Chunk := ⟨198, 18, 3478334266224967663347667124617748364423484584404305481420179250923156113852218837172270742158, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_199 : Chunk := ⟨199, 17, 23704769537063675939910977692193261621674240314772201970023870598962819783817883601821318, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_200 : Chunk := ⟨200, 20, 91998585731375511076487370394393857717253997323023802670305799694430168791739267474376176198350217205054, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_201 : Chunk := ⟨201, 15, 931443234203667503171300396532035601235924743970460954051147750801948130862475, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_202 : Chunk := ⟨202, 25, 9178804823216240603130515073393601947254509992597934977130000627368976087857454392703087687616848199994935878418980016899061572577, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_203 : Chunk := ⟨203, 22, 2228609629864592697960488611324947369204328196196927805205177045827485057291727123537044440045572506708868400039046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_204 : Chunk := ⟨204, 20, 91338076606454115466966700251831808363934660848288458340244392493498963130601625128669841374713593653585, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_205 : Chunk := ⟨205, 17, 22275877055249085945502402684008674998654755475569678712008817491880747010242675830556216, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_206 : Chunk := ⟨206, 17, 23205175978346737994471318579800498903660017894623840062196807723189139555166590848623578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_207 : Chunk := ⟨207, 24, 55702159653266701581933842974147584553029383304354098708186374844587673859467795620713088559541085452182760808204777608315529, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_208 : Chunk := ⟨208, 21, 14460755470593057723805023036008953331597860682760738233169359873185983883608474518705304520526951559673862112, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_209 : Chunk := ⟨209, 14, 5719868432865071985156421921652209480330729334100290844206556926475166099, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_210 : Chunk := ⟨210, 21, 14431994875087639246996776222835186265999594980608338042602484057267303013588447028137533961873482474973513273, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_211 : Chunk := ⟨211, 22, 2214488104718813670624646811564406523784321584875575365574453118213278153648345416018749803414168832847754023704953, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_212 : Chunk := ⟨212, 13, 34939488962214800830958121916683685275370388338980869084887341557813, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_213 : Chunk := ⟨213, 27, 224072344342670398883845468683869821477755260825245498742770498731991566364340426197615301799288787614956855697817678379632304075009947634739, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_214 : Chunk := ⟨214, 21, 14342692206046909152958632740135802442911145792626090173908298088488277570927335669779395984436305367548641216, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_215 : Chunk := ⟨215, 22, 2310701798127057979411324571106594579530442621852994441384416694854807477045997116908405870988840678567065921863368, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_216 : Chunk := ⟨216, 17, 21655174322195054996185654246884548915172363416849516025112744194735855695136216698838136, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_217 : Chunk := ⟨217, 18, 3565109194569927107776271898683037281416831176158049267173075255388412889044555665143172738683, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_218 : Chunk := ⟨218, 23, 320597481447473919039655069685787145546848243469041740256645975657009065186760670828216519739956219147068169976265255417, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_219 : Chunk := ⟨219, 21, 13866937355229140073841319289331087451352808410508307578638816694689095117837293742848662216547719386568635364, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_220 : Chunk := ⟨220, 18, 3726714961584871823338826619833841301301107515211650207329622690751378483661251238406494168731, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_221 : Chunk := ⟨221, 23, 367676754619639756908283630709279915289490483414282710748359767023015098407518187787582302211909648224403454850046683684, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_222 : Chunk := ⟨222, 16, 137969769261058701963561784306354029556275014095703478024107456148607089139466910948, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_223 : Chunk := ⟨223, 30, 903792923710131175970394011846217190244508980173240419858982536647618682039069989762629750633272879499370869185001754532180683513741321870285931774411696256, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_224 : Chunk := ⟨224, 22, 1834231761596172010550419340242100797428163365397271134125782393175004546924619377027343586822588081071027050191367, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_225 : Chunk := ⟨225, 14, 5550608399554776449341661254061252495456530083395407763670905741518926581, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_226 : Chunk := ⟨226, 22, 1975034707716383687269845554649559403805983463671173267417792122899053621049761284781544509252595108304876077182644, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_227 : Chunk := ⟨227, 24, 56628387398965801932746593401032032885635444537593908572968847550676885079614290285008947887807094167469548885346805707928631, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_228 : Chunk := ⟨228, 17, 22443299949530952812201884104136695291074516371250423163396773976216800244672487835475272, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_229 : Chunk := ⟨229, 21, 14834422403627393228333779783694756241864686949707412401499031926819430551691350819622165729306513702694874112, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_230 : Chunk := ⟨230, 22, 2087884479897442250088685825490125329887491521149504716898428838317178197830052243556862127049833139029537308834577, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_231 : Chunk := ⟨231, 11, 1274153504086867642330763682906058855005578528655329247792, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_232 : Chunk := ⟨232, 16, 145672151006778955126420623779955465296730985398948103855759765152152370006987193582, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_233 : Chunk := ⟨233, 16, 138715390686216822284868034134998288608654453034908842249606343951402832093848962163, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_234 : Chunk := ⟨234, 14, 5677687664141677812420142900517733137390309354893962277330038067264940696, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_235 : Chunk := ⟨235, 17, 22443156676476279703469623078456433859088237491914615894806958850104604322537438585683838, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_236 : Chunk := ⟨236, 22, 2043208310719899572900710476018055618849064647593508273651963681727438921530187680640593192207859550446153497685046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_237 : Chunk := ⟨237, 20, 92747017402410669367113062714805757753232223880246683333441210596484310469154295626730302182571422683221, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_238 : Chunk := ⟨238, 18, 3621042875974018183413496468914448425109914053414527128104803400465580239652332098362944287838, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_239 : Chunk := ⟨239, 29, 5340257681988174133571596142811982563726023664318199793617520901080806195041797914444932630562436371634496274340122322517294038228218878859091615985062, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_240 : Chunk := ⟨240, 20, 88515592321932975579179542007467373112818021547301069843674613192900209884623622633289868747807590945364, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_241 : Chunk := ⟨241, 22, 2284799899049564073813255108783876123435671075557600860949512367560549334438276876372193401302068878251808905271374, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_242 : Chunk := ⟨242, 19, 565034377877776232700808778621639658389772891987139104558450886366372960609510120240593299385597054, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_243 : Chunk := ⟨243, 16, 142486347274687704755866562304017793364012140358945731740022669099431932517740598574, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_244 : Chunk := ⟨244, 23, 370270061710524386256303011364596951474712252397158356516274710108515297651180742626347585979288200748977966739780144282, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_245 : Chunk := ⟨245, 21, 14729235577472480669731952463718613498970508239480086408853258842710328672926085066388921853266310998033882630, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_246 : Chunk := ⟨246, 26, 1457554487890457712389974039684534915793850716456887673108464193865137011417622895523894623692468302712395713713425496191841687397789312, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_247 : Chunk := ⟨247, 14, 5308997420319800385209426300987083362554380024639608446988677361860699214, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_248 : Chunk := ⟨248, 23, 369552173695779368663728330788737244192183197743315389769992481356639678302390349725845979164710252976923591980454850264, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_249 : Chunk := ⟨249, 22, 2026705294977402316779301913650446326683136227332546802490406017921038577319452858405493365640228300690750285734158, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_250 : Chunk := ⟨250, 23, 339868595015469627242411188797074014510775209010204244459977025463087624919880140093988425104702156836841391198114158891, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_251 : Chunk := ⟨251, 21, 14312609646914621049189475049546542299675202281851337187399570464640596472020001261786698367770016845299755416, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_252 : Chunk := ⟨252, 28, 36386636784746982603855061068695590298489269767641720824948063814359304331890905107361897632159459635901063422307329326134160072906388706627581816, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_253 : Chunk := ⟨253, 18, 3429309046343963135694265974908467063067508241947088126729663971945045362460535970255659685873, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_254 : Chunk := ⟨254, 24, 57506789694634780350983414938514428720838698495398137590502347036055439268101458173097207939199446695315566883836352237282942, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_255 : Chunk := ⟨255, 20, 88051614875672927931749385232597253425952765207248636749747634180820106474885220530987450136348920164102, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_256 : Chunk := ⟨256, 23, 365825567389271496238393737629053402999765469949674029629799911280275403350678677599945154358780387992220712143988697633, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_257 : Chunk := ⟨257, 19, 561423279197089033243594449776286243032115579958538829792357014549220022112287881829062958099145632, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_258 : Chunk := ⟨258, 20, 90584929328124404370661812439711381206466943160164786006597444293519651088192270663078284719838497264584, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_259 : Chunk := ⟨259, 18, 3508267422332513903688831554981608733608810132569942855859990175374358016714523093488790658376, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_260 : Chunk := ⟨260, 12, 233960827121231549073961258435770718758124282137738542196489337, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_261 : Chunk := ⟨261, 23, 332490598393108545660073596492844215317564081669035207253297123567513661728987566513280458325820600828373587395518686054, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_262 : Chunk := ⟨262, 19, 534642608242223887066305543844852198219787091635352680237933963545721596776467222300550302964015006, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_263 : Chunk := ⟨263, 18, 3338624961980910673929553453917836431311330366784150497165601918467435718284912161198161576596, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_264 : Chunk := ⟨264, 23, 354699747964317393961642102433784168326284906655472192801700489271062674930410422471257022733276307656957169163667797064, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_265 : Chunk := ⟨265, 19, 570381486049065754225276856323438795510988474811151778537674538758168888474932609997014114810313375, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_266 : Chunk := ⟨266, 19, 585824141864601430579386736283659383902977590470620357650005977400192733966724074841921474917886847, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_267 : Chunk := ⟨267, 24, 56926488177657550361676216946123272046452395167017410447959288137911084843953233564675227660612618432037492598225767616427046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_268 : Chunk := ⟨268, 12, 224280687889222347965630908874286420278914633181135785883793635, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_269 : Chunk := ⟨269, 15, 819800029098183779467279407638415603890444284492308384494677042419488190021367, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_270 : Chunk := ⟨270, 20, 83538257502366998743040628527345662253094958915794850818168058272573031368864742006842885508952961239262, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_271 : Chunk := ⟨271, 14, 5864926204677333933608975557054534868045394156762093657176593610969283001, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_272 : Chunk := ⟨272, 10, 9226748516968771882375854579201819607268144146396344, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_273 : Chunk := ⟨273, 25, 8531466053760688322746332412462528776006443577574335033054429420886421446923257812676177274084689951891033465191678439040528520206, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_274 : Chunk := ⟨274, 22, 2209720624983552315945951167498756484201215030990048752879050696259668753584997617428733306821011364340726441108902, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_275 : Chunk := ⟨275, 19, 582849242664718754913635340070910614881869465602647151717239799381837295130946069179280753513121892, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_276 : Chunk := ⟨276, 22, 2022087585911207769067933978189309545075473480786023187836461546957695188507752899894271913420245191684697618583050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_277 : Chunk := ⟨277, 23, 343571762648801476243678176403943359389170779768072081423368048088677879535994740438066340304919004496236198460547392257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_278 : Chunk := ⟨278, 18, 3640062652777634743580219757794485528689781540726305544444787078080026534569050077776550101050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_279 : Chunk := ⟨279, 26, 1394649946310782558263024777359052596206748791584094258051897279949014539763226635901856955317983197937429529840867317462571344393717791, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_280 : Chunk := ⟨280, 17, 21559534457464135019120553587987310691526209252002362941613812862295325815249857547009384, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_281 : Chunk := ⟨281, 14, 5206200572809079756037451591146746246720342361276096115172578097459920643, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_282 : Chunk := ⟨282, 18, 3560984903625725374334690826835254577080549112999466878140069917678120737366466479799047637688, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_283 : Chunk := ⟨283, 23, 368817629061688028843711618341008633552729638449333174191251803283402965308061627029320277240830303156814925027808314261, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_284 : Chunk := ⟨284, 18, 3504526665585036426184018513972117329213266777739266681216158417457337723658465254416036311537, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_285 : Chunk := ⟨285, 21, 13866651217092008789003453604468218921563663747105959856427880573596517677948550097252757164293620813371930324, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_286 : Chunk := ⟨286, 17, 23513811093523015483670471807276901981650227975093298729007696511140705262878041157185000, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_287 : Chunk := ⟨287, 18, 3741566857280747799441340309602234078251202866327805125951988342441144673090760114249596026629, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_288 : Chunk := ⟨288, 17, 21727273814679938336073423052628523502748235738265950488654871289210972195797735964606469, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_289 : Chunk := ⟨289, 25, 9150921873382117999876685462261621773376698948697351699708904151409938132118657179918353374494834804562727803091030155581164175681, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_290 : Chunk := ⟨290, 16, 149605409298570973087031949593991887279916295067385910662179943940056783300352881106, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_291 : Chunk := ⟨291, 20, 88048573570744800094116121398901497533817683597754917769457942516245324650705112077015150428316037182946, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_292 : Chunk := ⟨292, 12, 227911461892151183270582430549487355777190784877204879534230525, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_293 : Chunk := ⟨293, 21, 14639743583418869275521194240067319395384097361392572474660539810704611667153838851093178370210410707365860528, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_294 : Chunk := ⟨294, 20, 82688029466411387741627044313024979621804885840692280886686171786165586412727003728935686000765244539050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_295 : Chunk := ⟨295, 21, 14773040789932768515160904657126617674321485713598793504653202391440192344772807825037629934966658659391981318, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_296 : Chunk := ⟨296, 21, 14713533687232788867103594547917758988023314954112886378853757777755073699877520640419160803010542011099923634, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_297 : Chunk := ⟨297, 18, 3470469596707991027657235291711620532169323325816548648975681077286979870745139130944167184943, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_298 : Chunk := ⟨298, 14, 5901677892173884421575873674042651845654138852549931221378229430175706709, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_299 : Chunk := ⟨299, 26, 1358477159155938490904037211263567999874619185176652698594266388076880403832100478374132645704551887642255269718035368001428362385963693, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_300 : Chunk := ⟨300, 21, 14479362520079032238263863652230720881585397978607244825913307091457787208451667182022180078816283343869311841, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_301 : Chunk := ⟨301, 13, 35553052066472497319370329077845608502145030892230567174976819577326, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_302 : Chunk := ⟨302, 15, 843721476321336979973012577979898228872189437364081386405260609551339659724115, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_303 : Chunk := ⟨303, 23, 337287335718737983002083541233272413449085410750255633871471920103982243759261117761776043207288971021898750099371266943, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_304 : Chunk := ⟨304, 16, 149292291572014737271676831531765751579342826144043004653815665291133585535711025740, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_305 : Chunk := ⟨305, 15, 906676371930964943684538835980464101006836093861060635455166670763496969931313, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_306 : Chunk := ⟨306, 19, 575111022426458576189022238013583916154241301584509603768107013674791749942880226168763786911487320, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_307 : Chunk := ⟨307, 20, 84289694946030761107635888695571582618053324351184228586728365962242730109731500683071633321916472421366, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_308 : Chunk := ⟨308, 18, 3470421527664738957669989404687311424539541178029936597769203373190923858295138805014167830152, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_309 : Chunk := ⟨309, 22, 2167524370984681634412499531721540749757716636747016067193670341394253216286455472642555530787990259869825694104318, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_310 : Chunk := ⟨310, 12, 232030754467036163465102852809598709369881683679135820124103214, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_311 : Chunk := ⟨311, 24, 58034407458207312159808009813523829987676799539001739311855799122856377625683386780668794402051453194053648167019132486074894, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_312 : Chunk := ⟨312, 19, 587013962976707907028501138722976513578039510261205259749352802681384261096168065458344581750921842, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_313 : Chunk := ⟨313, 18, 3609770530666025874655841226422293563779989046117316336774297541211570613138254380948489971734, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_314 : Chunk := ⟨314, 29, 5662451855979988437307756577981826480183875974942075087168573992156942094893974577785710355111220819961015403675470897378447037184415065501855235584160, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_315 : Chunk := ⟨315, 18, 3715373218322753978852017105646293191853898775994248623443069026520840067221122098787285005428, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_316 : Chunk := ⟨316, 25, 9105228173270266496289223353537846813149547313627625963360722518100601062462391162559291484442116399847842061649680100206790086584, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_317 : Chunk := ⟨317, 21, 12010457243542593126004467993185208647615307938755656782826021989449774473537350143929177701053028692464055046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_318 : Chunk := ⟨318, 25, 8947167809158394521369378673872019221345005264173958224114968158744076400756339861318561037616873929919157053184192785022955050574, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_319 : Chunk := ⟨319, 25, 9039847315569428025606761775467966107969842696848685685629386047369382156992449852950186934222628471505879096734790901389172431734, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_320 : Chunk := ⟨320, 23, 339873405852427029258700712808686609931809594424120189246867566788141634756688582548399676238020435812599947207575856578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_321 : Chunk := ⟨321, 15, 867462152172228367377495865120368834592591443346400826516011610057968100292261, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_322 : Chunk := ⟨322, 18, 3564822893269866745649708008492454028931852683811006226753928878444705253029360539875527070216, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_323 : Chunk := ⟨323, 19, 461462518454180306270006566982166241894656755126912945062366201235136173822009882411232038211279046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_324 : Chunk := ⟨324, 24, 55749667345639034118579565114438487748303081994883428549160908694762674719489243132050391603588213850474101612157900614447567, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_325 : Chunk := ⟨325, 16, 144748959596223945461431332594719430345097017425333379672321345213184541567024311686, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_326 : Chunk := ⟨326, 22, 2151112252681265640560935866998499558192590986132150373141377600897163738929204143001948561547533052695220275643890, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_327 : Chunk := ⟨327, 22, 2296591308720353267623795592515547993925795756217383494348350896930316839543083540753032270819582416607212376866318, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_328 : Chunk := ⟨328, 13, 33334765956501315028046193376117662017055998647987652160650843125122, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_329 : Chunk := ⟨329, 20, 86635620846380336635931287381259084504814830392631793257502374618372864641300565528695461018196515538326, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_330 : Chunk := ⟨330, 25, 9197146040341200815749761517061584958622567618971324232494150415084345127880743051906269802730805541683818333089793240175710678314, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_331 : Chunk := ⟨331, 17, 23800109687708935290574365703201110504293160403329448174787598845515873638548594161882642, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_332 : Chunk := ⟨332, 29, 5685560544083400768120811234633269238557190413107078135211153851711679582831142523326812301995399791385235344051586117176854800161809967570383591296600, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_333 : Chunk := ⟨333, 21, 13495527353430194379215345511618426362698385395070538959862675604820251379019563826570377723663016849757085050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_334 : Chunk := ⟨334, 13, 36661849881523944423592920630014825545392587721609864426091632390206, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_335 : Chunk := ⟨335, 22, 2284858967053794692211792356130927202226904692951347282156917547859266458137104186245526426985399971619260637181644, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_336 : Chunk := ⟨336, 20, 91721898578968257350610935657997085040949785919392173329788878500091429651792304661327449945836340695689, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_337 : Chunk := ⟨337, 23, 365825597865926200827303662999115417749870627830370237420707976981800181864932284245683389291505809139606114807398328524, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_338 : Chunk := ⟨338, 23, 356227443853303498283144562098074239299073799394063279730440980165230157294635549398777777722250081186225876515015713061, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_339 : Chunk := ⟨339, 21, 14313174514556657750761023745231568188394186261503097898676396344690311684426435765486485769137057037515794536, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_340 : Chunk := ⟨340, 20, 93595415440411826557922447401613200053953304797979048978024335735197436256837957592752588631148338734269, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_341 : Chunk := ⟨341, 21, 14535117580342203389121769914466165947998588425084116987829891710562809222656777758752807352644701578799676527, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_342 : Chunk := ⟨342, 17, 22727337775770410546129890663511936400296288219491832711243509004774971938914434709571284, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_343 : Chunk := ⟨343, 19, 538814855705755351383474222893593817095071216404006581824034616741483971633172989051242123304144380, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_344 : Chunk := ⟨344, 20, 93687073055436374389006936293271682961882841381660982981372355320573560918836586080935826514452605089057, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_345 : Chunk := ⟨345, 24, 57507160849690937346625581959055898601552931394326611274643531273370640820072141544503132946740250293707767688563652201344159, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_346 : Chunk := ⟨346, 14, 5683503222366526363843809253333370817552616164305548272751334700859845048, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_347 : Chunk := ⟨347, 22, 2291959073836731279378289145806210048026663108003983120920366595232191532401589335233992366465780160527475418730581, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_348 : Chunk := ⟨348, 18, 3715445550417265243437797343378988466294036259595149664586460834949157202181674526321244286472, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_349 : Chunk := ⟨349, 21, 14061901752411393477849733413572394818771747702668528719911627845482297089831878425513555248276443107478478428, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_350 : Chunk := ⟨350, 17, 20749826653460219569135974707103712042004155493208682411220220437865766872202961993543113, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_351 : Chunk := ⟨351, 19, 567372832383677526714027995769354241061586518533469142603849637872609883342645177117268891558229528, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_352 : Chunk := ⟨352, 14, 5792261674767517986863045400219038541121419559594474512294479594722371370, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_353 : Chunk := ⟨353, 22, 2310836361369206363262920364858199464072870685693539056630289481870656999498025916948349140731913475001850676048065, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_354 : Chunk := ⟨354, 25, 8854844778603407599049168565786935768976023315019249159696815532688562348320364044080341278684283464160168934845337504794498851736, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_355 : Chunk := ⟨355, 23, 316558586882964097210259206120827587413326100375669806585250076497360368865318643820164661910011491520486261738261995582, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_356 : Chunk := ⟨356, 18, 3741542714588835032712123069451014854533010679777697757797218096206329145506182118720601369788, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_357 : Chunk := ⟨357, 9, 46982606904634771706646897995279590505458054943, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_358 : Chunk := ⟨358, 23, 368794204258436235911231557935411834100164673613493906514343514439335511527120285741682943275876456925127383788439225681, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_359 : Chunk := ⟨359, 25, 8808909427835027482396189821229306847875479208827474357534574925498928705889935876640878901287695608517667267708458764290433723047, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_360 : Chunk := ⟨360, 12, 241707889563513570007855094289219619724888269558011581320000578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_361 : Chunk := ⟨361, 25, 9243661249590837819340071200332598348232094861483210160818565075665961473450852474310347677133799390350534428761986187316994394900, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_362 : Chunk := ⟨362, 25, 8614887072641972832861882099878827063969885722869456562029045980731861969571471505971500664396083014570605926494618684030286511267, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_363 : Chunk := ⟨363, 15, 922972460683549508922806116168346338714319829150865086171289957622934016000488, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_364 : Chunk := ⟨364, 22, 2280135627641808061645118340406135652269386243267211999976203414932339613847981081095283600440642663643112861383372, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_365 : Chunk := ⟨365, 20, 93689439178796098755498964300041571725691819341033053440809512600538278132519346490472461982944923700152, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_366 : Chunk := ⟨366, 18, 3670090304905356352918569911977423589974743830575248584946589949538980559702939402576800400793, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_367 : Chunk := ⟨367, 16, 150059801979916529182010330168214554440292587855908725701082415586328775620932143582, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_368 : Chunk := ⟨368, 12, 226708977676169356239232986640036274344272001764312323650077009, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_369 : Chunk := ⟨369, 22, 2296578134591691760062546152973783500321230338722755110703984598491854536681560932270367611998574432463071205270219, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_370 : Chunk := ⟨370, 17, 21489090421959583356984951236518180512951833974341654018564103554091662741965388650348694, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_371 : Chunk := ⟨371, 16, 149877312714248023033917004599250320849741814439393648502354035351701654954630505050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_372 : Chunk := ⟨372, 22, 2233201123674470536481807164960000690094427470976121612865226219538640941891818979992665940090357304613898911014105, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_373 : Chunk := ⟨373, 21, 14699246735027917619378020116903252086409499366660133812051734543234105698760798365425033444429543459915501367, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_374 : Chunk := ⟨374, 20, 89740115909984118907383073517516235841192109193657029440305086616601821073624668005129826038983446353636, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_375 : Chunk := ⟨375, 23, 352512688231556529105359523195312552950737103710310974848440198395365178846897047166688533580403417235002765541203011272, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_376 : Chunk := ⟨376, 16, 146863581748382846738012862579872035525300297926459789218565938041801061337195953807, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_377 : Chunk := ⟨377, 15, 919987737644570575579013413475891338020305049915176184801791920533990923943421, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_378 : Chunk := ⟨378, 27, 203276029117395384017869411860915566922444726590726141300531983370636345141131978396570881143432272090189100952875465437620386199465199669379, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_379 : Chunk := ⟨379, 18, 3429476161236162594169870839271262825799116166577928676300135426639194879494050007828094910949, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_380 : Chunk := ⟨380, 11, 1280096980708010820730646193136497820684209943076373306900, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_381 : Chunk := ⟨381, 13, 34748256499207102842039108647463766975761651206855169819137494557320, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_382 : Chunk := ⟨382, 32, 22653148749886381229816970066113323085567104885117378699684908717956512355972218486673159488179437034882303991373040447848397758585996463668938686555183422736390733694, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_383 : Chunk := ⟨383, 20, 81936617041348271193957585887729537975959433608850869687194376802478959492512036070644724607633661393047, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_384 : Chunk := ⟨384, 27, 229609257825924576643878279768769627131131500887098204485210476690889852293874581868613996845470088575675054512519926696363458702971499221046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_385 : Chunk := ⟨385, 16, 149125173513267018807633497088898402910527759978656456592330925832682152491428653738, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_386 : Chunk := ⟨386, 20, 91808778187093647061682374320041134920840223570012033682609218293619663086029047113170797923897010896377, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_387 : Chunk := ⟨387, 18, 3741733285701748669759825841997167429350993566924897500253932891817011146614908897628117471211, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_388 : Chunk := ⟨388, 18, 3365032783287527239569577044014255789176125948861300606049166570819729293234768805836376996215, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_389 : Chunk := ⟨389, 16, 147622531546562256629278419594654553856435755783322671433609247239111473565662882919, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_390 : Chunk := ⟨390, 21, 13673659941910541440708136327390171239445900125946869741983710010352617482911344151855188865499549792872677740, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_391 : Chunk := ⟨391, 16, 145662486838379328651692112422778536857191297495697353437246974992169153452579014102, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_392 : Chunk := ⟨392, 22, 2303573978876542009938062711883198877532162525418887890490995490477238933813322744108641230205204829363640162073047, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_393 : Chunk := ⟨393, 23, 365844293938675708654081625510979927011994141831339360946220528767038532422052313880839003984519200741560070752180179954, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_394 : Chunk := ⟨394, 13, 38077046047426898205394600547986338875871536080119110974502643184103, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_395 : Chunk := ⟨395, 18, 3752982480685982385436922921068062830396925721540105660716841773123524609350171095804311991740, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_396 : Chunk := ⟨396, 12, 241948445530672037988321111870372991485286957883634949474766494, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_397 : Chunk := ⟨397, 23, 366968441298977054451926799841966120345213195311678127686243569631353198357839627726149041307875526159571886468676640949, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_398 : Chunk := ⟨398, 18, 3526952451670619727209872984012540724581898863049651015021797500913043060313870818680328090526, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_399 : Chunk := ⟨399, 14, 5019380020012036422125555952727359191885797714092265035274701117839826318, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_400 : Chunk := ⟨400, 18, 3666779106023836750567738801355838187121739043062340951138518104747089868388223126121210546155, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_401 : Chunk := ⟨401, 24, 58218314123420002945496288041092643154608645231943626175447527023302774837902570758007792171493565566646674935438452070625854, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_402 : Chunk := ⟨402, 16, 147621599836499243590478922251115147229401806695863640888265743223090861575649944127, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_403 : Chunk := ⟨403, 14, 5447970715192298466559256611330742464876860556007080039800935108983708287, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_404 : Chunk := ⟨404, 18, 2988428119695587987517154437835088456134507510680659877971372095051120246047174007354119659598, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_405 : Chunk := ⟨405, 21, 14580804169651165199611122738642834750517977464164636151432124388937407124522916739122803214836807210541447844, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_406 : Chunk := ⟨406, 18, 3613559455121585806569935144644971029355963916975711173389174893743648246024087280262878314891, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_407 : Chunk := ⟨407, 25, 9058304702761780717842779835054146483536854293625734933830622733595606318471608723812838161310294695755204965353504814941375571416, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_408 : Chunk := ⟨408, 20, 89646079624450335716257657850382066750602729840634787802643763955179818800278577076917432024729461892957, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_409 : Chunk := ⟨409, 16, 146113175399438133329797151269554336919333922942827341632316379210493436824854391735, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_410 : Chunk := ⟨410, 18, 3696426294926971166964911489437016573994093836763574892682365789156103458757605108898695834894, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_411 : Chunk := ⟨411, 22, 2097107393768937913650177337001141846765798367182445377182728812193193850870947027191703291319259653785363989964948, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_412 : Chunk := ⟨412, 21, 14832733732534219939613575063017903025211440455852700950147320458899030960671823282461698584567196832157169421, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_413 : Chunk := ⟨413, 29, 5731636276261254063986994885696179195755999697326903865428106869782639829970921558396814179695691846840788614643828645447142242586750943540500444881100, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_414 : Chunk := ⟨414, 24, 55576861436904444897032451415867675155888443034447906284289840995484012614284245799026654369139271043819462373583020926416057, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_415 : Chunk := ⟨415, 27, 189641421386855258688671079289333704732446117531147501618710436294246395427159512615139347950201026136349097547690289457236446106063587093113, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_416 : Chunk := ⟨416, 16, 146888366169123909710550232796459411288021541865549915623603508987290549929607540257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_417 : Chunk := ⟨417, 22, 2160632288515537101580684382562362196934312026304034655392582736746814450798389890533209580127621423405537939879319, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_418 : Chunk := ⟨418, 17, 22084611499004714942716148545205444788899092062806645814346715279390311867883332351812064, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_419 : Chunk := ⟨419, 17, 21775233055348365441517280148131404071900086792003920909689975893914094440817809984084269, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_420 : Chunk := ⟨420, 22, 2273095392220862787818238290833978580053801757827044416092224676208346060823306646168329627684070724685609319142261, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_421 : Chunk := ⟨421, 22, 2237880485283729749953298014626596126333249112510060895138742761134827658726501891376803789976377577343995215715690, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_422 : Chunk := ⟨422, 20, 87577426248959298024811437987579564304865020072225988200912119942754251983435565563378337404169459268905, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_423 : Chunk := ⟨423, 21, 14402099117057140584479001271719931772744513965074446153999448769834726171104033649022282380981771155696226808, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_424 : Chunk := ⟨424, 20, 87867079255957950035115482727276527443909603634409911664913055993064859000876381976939855629756155559478, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_425 : Chunk := ⟨425, 17, 19915359395116296305763522960964696413233326260596366021047818191064627465861502379960998, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_426 : Chunk := ⟨426, 23, 347347607524275301697416793251337249356039273531623462240762216814024764396519761785057213351831890386755991473508964539, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_427 : Chunk := ⟨427, 15, 853147694216362391929009150847979798528480842821297601870336745696802046447367, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_428 : Chunk := ⟨428, 14, 5919191604012298189856773799654422989998971936073821991762334100377410152, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_429 : Chunk := ⟨429, 22, 1991506622829422703491197523975324100236090249612574399505230059088184593700958515957075090335731315389581744547740, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_430 : Chunk := ⟨430, 22, 2273185530674224589842386276000919493609358427614082048966377728093347879814300748456654175237046844482847293968736, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_431 : Chunk := ⟨431, 19, 585808808478612970635201034067069237028584349535416199540810234880531864516345430051473446593006264, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_432 : Chunk := ⟨432, 19, 522747210263698170650173400333717887862100919907500874764187063052018708739009819987228622785848158, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_433 : Chunk := ⟨433, 24, 53524617161620378152152945298399652862833487333022735018103025207366852302650170747780920989532650935053754832318329034178576, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_434 : Chunk := ⟨434, 21, 14757901413790229752715954539255941937534990172386292591799590179431348865830339120546158065172061555219700154, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_435 : Chunk := ⟨435, 15, 724247662588749956975222071359157275023342862751723376090637883249602001839046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_436 : Chunk := ⟨436, 20, 88236032143608449587206369581169847523030910651279688097692159227124421945923469575552816146805524931687, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_437 : Chunk := ⟨437, 13, 32187466333824479399179183733100013869574157637950179860954544392062, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_438 : Chunk := ⟨438, 19, 546568164354096907635009306965120441525915758809823976993181647065477595431238080249746964005011324, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_439 : Chunk := ⟨439, 20, 87400126548979851878256136828395912775415590919122229177845620576331516092697258799382554267852841950474, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_440 : Chunk := ⟨440, 17, 23680652055317621660523799182920229468684860954403637703633863334487659135915077075846377, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_441 : Chunk := ⟨441, 27, 227980022449287729983622857045081917172095882609220022490608934828768477615196915180036873114006563305811837800768980884709783278561666547379, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_442 : Chunk := ⟨442, 24, 56921329578414527346526464420038485700459782972577237408040698852142215999202415214768496753412935136712811289510515710262209, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_443 : Chunk := ⟨443, 16, 144599053415070715738623614411350001905164800936464298874916306608564174549291182120, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_444 : Chunk := ⟨444, 25, 9243835239372154805180723797535582931269222445316106469376190042225563447866343857755468213315746612842418549015764944410675202422, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_445 : Chunk := ⟨445, 17, 23132799392942781001915224846725356595647262334889414200190374631527781699165678433972256, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_446 : Chunk := ⟨446, 14, 5701708505722603139354236599673589955240544139106525263769747514677683684, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_447 : Chunk := ⟨447, 20, 93410961232266167674327772949099568058658508873090199779704638913546082966482256412391651766187029320947, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_448 : Chunk := ⟨448, 22, 2284799974803867152903110614584076689454723873297524223961218745268790584072616345627195894509716153328313448592473, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_449 : Chunk := ⟨449, 18, 3289722431773167547025253544102271635233062785254372480286661362414450664682073257102583407057, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_450 : Chunk := ⟨450, 24, 52178675603320029688121757013970781489312256538808002015276865563459283809073240156144373864756800045422734490482062437624576, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_451 : Chunk := ⟨451, 17, 21488640622283858832378273962276889665498965799045041879244180545346908161185051602442064, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_452 : Chunk := ⟨452, 24, 58209774331631795766850667733720102813624665449964063706039348703155510069863007440824898727143115621403808057270892969884257, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_453 : Chunk := ⟨453, 26, 1460526218088257112543405820561396764607417395118193517050540923003787892545391133117376078735336164501434639083285239231116083497617050, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_454 : Chunk := ⟨454, 14, 5961640870046514582191789634024820600045485628741146681588642915530280954, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_455 : Chunk := ⟨455, 16, 146860720586987249719474349816366972749128598512321262866974155039203575600818508051, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_456 : Chunk := ⟨456, 25, 9252976322203215631275937404505371396085699614830636942736910734216127965102440978031724710087551671668264210070615327029378797332, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_457 : Chunk := ⟨457, 20, 89927498403120656989076870449950474394877216841514967041756768975224705423240033638837566122727369186577, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_458 : Chunk := ⟨458, 29, 5749012675359400389927773814507030841277302186653054842539754537883753952387952198932326212168035946392250261788539069732718891689065580070925879698578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_459 : Chunk := ⟨459, 24, 55866833672221195768000377821865903937445734239625279572518191975958447439743489209790184991406558308207606178197182937168262, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_460 : Chunk := ⟨460, 21, 14015936066431124923047577010069419906979471929878426595614486376498614072409450725254180804226096171271855681, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_461 : Chunk := ⟨461, 14, 5804420187457691721026831316933901763818072641046124838953176013846031312, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_462 : Chunk := ⟨462, 26, 1337632139523042993455567415320925881347682194975408936388241704475988053261908421756943566095859456943785780188329614660065501200837889, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_463 : Chunk := ⟨463, 16, 146111267913070230859634020051324930843069666542947256461824175832000871560929945173, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_464 : Chunk := ⟨464, 17, 23562073064120826646197609979456652252626086285257287851703245640507961891240790404955896, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_465 : Chunk := ⟨465, 12, 220653483437918151206769622667837345259156886874855407227939424, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_466 : Chunk := ⟨466, 17, 23276388998271746627988175806612972912548957880025071965406114870414804478295387568430969, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_467 : Chunk := ⟨467, 29, 5333614930331458086427590753832517272752347347729635811334533881764110387779930117546699966855591280429242078922313011698871531952325112193674727268153, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_468 : Chunk := ⟨468, 20, 91622542169191958006952044528125277154346898562780566832831033231832306000278808648097066891811631714339, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_469 : Chunk := ⟨469, 22, 2256682158846185242448655997707393409409639837134270166482623817635177602871691518189130789363517105018189732017838, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_470 : Chunk := ⟨470, 24, 50478284758634169132480119653298231783615462397241859600073830856340687474077350725414775182185408445477729037714525950778527, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_471 : Chunk := ⟨471, 20, 90865730554362652630694152476784840822802782407366549664721584071263048096769882207450609168384886617740, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_472 : Chunk := ⟨472, 19, 577494792330408257776698886155614520636451679036010237902265971201570909939172287673194182611050852, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_473 : Chunk := ⟨473, 16, 149877532236871205200481969695810126088228678860940010756831570853590367059697522120, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_474 : Chunk := ⟨474, 18, 3673783324622347465757518440848728636832580399799881197399167879049822357995138350128907184697, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_475 : Chunk := ⟨475, 22, 2151186218098208500535266105591498466655831630239386064915419183740354742168754001615563756953787274537368298317367, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_476 : Chunk := ⟨476, 16, 149127991729729566634631341990125988398708587664068439621958693143440964964534255046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_477 : Chunk := ⟨477, 17, 23085736910635970664397784406511706109352566833230758174302034239117059141884466633634436, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_478 : Chunk := ⟨478, 22, 2336442652113824505339225956068916867966867093728590665915096345033189003510163791120371926358331643604253120480488, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_479 : Chunk := ⟨479, 21, 14283656438020587332863852859701374148165355880278720648491838574037065944112040182678507003572215470468474022, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_480 : Chunk := ⟨480, 18, 3760369190720458641606761515067555555124286202731237232682331008130294473990178794013031413313, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_481 : Chunk := ⟨481, 24, 57038846650685987448063770910643151517074402509718471005874943119443396107788684412551991055115195212360605011823650233226524, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_482 : Chunk := ⟨482, 20, 90586128077404699051753135595522316185811405659025009660876189021936726376119347569428818347218862678152, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_483 : Chunk := ⟨483, 19, 594744584301719084250962078353274572929024086144722049517546250929793120784151736853910090708248324, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_484 : Chunk := ⟨484, 18, 3590943299915979337303052988497514724223303389158875923118825516922966286746297776727212450952, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_485 : Chunk := ⟨485, 14, 5973914493962387946288386607306737747807574920405815362012331395397285374, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_486 : Chunk := ⟨486, 22, 2303573205985433909366582676520009001669218946371663537212082844499812536932108956240287290048110021921338917146907, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_487 : Chunk := ⟨487, 20, 89650277624762883051788225548918430888782309421674943079816478595072535874299265472807903943560347529370, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_488 : Chunk := ⟨488, 18, 3462984031806059402760493526549902068363229489391392835651633785820623463955678725527675557417, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_489 : Chunk := ⟨489, 21, 14609838407862685196653668000646216535469000529634643765348353452777374291125688085864166873685814159889307274, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_490 : Chunk := ⟨490, 19, 588791325393461599663138422504870096993967972120493795638563782423781689653206651949687215022271595, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_491 : Chunk := ⟨491, 26, 1387347266486771075653647378402548403014185552347023219269611494552312239164230014524113667300360913058024279533383481141787402550935416, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_492 : Chunk := ⟨492, 19, 587047841586716128891885269676629408159302273786951293619925611779377747469263248686503410256935046, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_493 : Chunk := ⟨493, 24, 57625808072064096963030005856139818320395492453916815345848494509677571602492272835079041820219148682980460630512039717098109, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_494 : Chunk := ⟨494, 15, 946694351000025208749024406888537766791507258305093469796580255035067878172265, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_495 : Chunk := ⟨495, 19, 562033372101500744435008471438115985591100753234962815531062931708126734010103487732713368432864578, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_496 : Chunk := ⟨496, 20, 81752179574500191870464851775554354128848555394395757997947645262266512589729266827561509545360546177004, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_497 : Chunk := ⟨497, 25, 8919751999596991317508038810226685272555886653071828471394087635277265486498786035657972119789189399596274427682643100319055673366, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_498 : Chunk := ⟨498, 17, 23037316120977320148582004689887252453069317826862396780221791439231689346521164956519417, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_499 : Chunk := ⟨499, 20, 93873865356397031823821491538984008545217649209947656021714739488513486003675510921670468410322533314111, by decide +kernel⟩

private def masks : List GoodMask := [
  lowMask,
  divisorMask 2 19 (by decide) (by decide),
  divisorMask 3 19 (by decide) (by decide),
  divisorMask 5 18 (by decide) (by decide),
  divisorMask 7 18 (by decide) (by decide),
  divisorMask 11 17 (by decide) (by decide),
  divisorMask 13 17 (by decide) (by decide),
  divisorMask 17 16 (by decide) (by decide),
  divisorMask 19 16 (by decide) (by decide),
  divisorMask 23 16 (by decide) (by decide),
  divisorMask 29 16 (by decide) (by decide),
  divisorMask 31 15 (by decide) (by decide),
  divisorMask 37 15 (by decide) (by decide),
  divisorMask 41 15 (by decide) (by decide),
  divisorMask 43 15 (by decide) (by decide),
  divisorMask 47 15 (by decide) (by decide),
  divisorMask 53 15 (by decide) (by decide),
  divisorMask 59 15 (by decide) (by decide),
  divisorMask 61 15 (by decide) (by decide),
  divisorMask 67 14 (by decide) (by decide),
  divisorMask 71 14 (by decide) (by decide),
  divisorMask 73 14 (by decide) (by decide),
  divisorMask 79 14 (by decide) (by decide),
  divisorMask 83 14 (by decide) (by decide),
  divisorMask 89 14 (by decide) (by decide),
  divisorMask 97 14 (by decide) (by decide),
  divisorMask 151 13 (by decide) (by decide),
  common_2,
  common_3,
  common_4,
  common_5,
  common_6,
  common_7,
  common_8,
  common_9,
  common_10,
  common_11,
  common_12,
  common_13,
  common_14,
  common_15,
  common_16,
  common_17,
  common_18,
  chunkMask chunk_000,
  chunkMask chunk_001,
  chunkMask chunk_002,
  chunkMask chunk_003,
  chunkMask chunk_004,
  chunkMask chunk_005,
  chunkMask chunk_006,
  chunkMask chunk_007,
  chunkMask chunk_008,
  chunkMask chunk_009,
  chunkMask chunk_010,
  chunkMask chunk_011,
  chunkMask chunk_012,
  chunkMask chunk_013,
  chunkMask chunk_014,
  chunkMask chunk_015,
  chunkMask chunk_016,
  chunkMask chunk_017,
  chunkMask chunk_018,
  chunkMask chunk_019,
  chunkMask chunk_020,
  chunkMask chunk_021,
  chunkMask chunk_022,
  chunkMask chunk_023,
  chunkMask chunk_024,
  chunkMask chunk_025,
  chunkMask chunk_026,
  chunkMask chunk_027,
  chunkMask chunk_028,
  chunkMask chunk_029,
  chunkMask chunk_030,
  chunkMask chunk_031,
  chunkMask chunk_032,
  chunkMask chunk_033,
  chunkMask chunk_034,
  chunkMask chunk_035,
  chunkMask chunk_036,
  chunkMask chunk_037,
  chunkMask chunk_038,
  chunkMask chunk_039,
  chunkMask chunk_040,
  chunkMask chunk_041,
  chunkMask chunk_042,
  chunkMask chunk_043,
  chunkMask chunk_044,
  chunkMask chunk_045,
  chunkMask chunk_046,
  chunkMask chunk_047,
  chunkMask chunk_048,
  chunkMask chunk_049,
  chunkMask chunk_050,
  chunkMask chunk_051,
  chunkMask chunk_052,
  chunkMask chunk_053,
  chunkMask chunk_054,
  chunkMask chunk_055,
  chunkMask chunk_056,
  chunkMask chunk_057,
  chunkMask chunk_058,
  chunkMask chunk_059,
  chunkMask chunk_060,
  chunkMask chunk_061,
  chunkMask chunk_062,
  chunkMask chunk_063,
  chunkMask chunk_064,
  chunkMask chunk_065,
  chunkMask chunk_066,
  chunkMask chunk_067,
  chunkMask chunk_068,
  chunkMask chunk_069,
  chunkMask chunk_070,
  chunkMask chunk_071,
  chunkMask chunk_072,
  chunkMask chunk_073,
  chunkMask chunk_074,
  chunkMask chunk_075,
  chunkMask chunk_076,
  chunkMask chunk_077,
  chunkMask chunk_078,
  chunkMask chunk_079,
  chunkMask chunk_080,
  chunkMask chunk_081,
  chunkMask chunk_082,
  chunkMask chunk_083,
  chunkMask chunk_084,
  chunkMask chunk_085,
  chunkMask chunk_086,
  chunkMask chunk_087,
  chunkMask chunk_088,
  chunkMask chunk_089,
  chunkMask chunk_090,
  chunkMask chunk_091,
  chunkMask chunk_092,
  chunkMask chunk_093,
  chunkMask chunk_094,
  chunkMask chunk_095,
  chunkMask chunk_096,
  chunkMask chunk_097,
  chunkMask chunk_098,
  chunkMask chunk_099,
  chunkMask chunk_100,
  chunkMask chunk_101,
  chunkMask chunk_102,
  chunkMask chunk_103,
  chunkMask chunk_104,
  chunkMask chunk_105,
  chunkMask chunk_106,
  chunkMask chunk_107,
  chunkMask chunk_108,
  chunkMask chunk_109,
  chunkMask chunk_110,
  chunkMask chunk_111,
  chunkMask chunk_112,
  chunkMask chunk_113,
  chunkMask chunk_114,
  chunkMask chunk_115,
  chunkMask chunk_116,
  chunkMask chunk_117,
  chunkMask chunk_118,
  chunkMask chunk_119,
  chunkMask chunk_120,
  chunkMask chunk_121,
  chunkMask chunk_122,
  chunkMask chunk_123,
  chunkMask chunk_124,
  chunkMask chunk_125,
  chunkMask chunk_126,
  chunkMask chunk_127,
  chunkMask chunk_128,
  chunkMask chunk_129,
  chunkMask chunk_130,
  chunkMask chunk_131,
  chunkMask chunk_132,
  chunkMask chunk_133,
  chunkMask chunk_134,
  chunkMask chunk_135,
  chunkMask chunk_136,
  chunkMask chunk_137,
  chunkMask chunk_138,
  chunkMask chunk_139,
  chunkMask chunk_140,
  chunkMask chunk_141,
  chunkMask chunk_142,
  chunkMask chunk_143,
  chunkMask chunk_144,
  chunkMask chunk_145,
  chunkMask chunk_146,
  chunkMask chunk_147,
  chunkMask chunk_148,
  chunkMask chunk_149,
  chunkMask chunk_150,
  chunkMask chunk_151,
  chunkMask chunk_152,
  chunkMask chunk_153,
  chunkMask chunk_154,
  chunkMask chunk_155,
  chunkMask chunk_156,
  chunkMask chunk_157,
  chunkMask chunk_158,
  chunkMask chunk_159,
  chunkMask chunk_160,
  chunkMask chunk_161,
  chunkMask chunk_162,
  chunkMask chunk_163,
  chunkMask chunk_164,
  chunkMask chunk_165,
  chunkMask chunk_166,
  chunkMask chunk_167,
  chunkMask chunk_168,
  chunkMask chunk_169,
  chunkMask chunk_170,
  chunkMask chunk_171,
  chunkMask chunk_172,
  chunkMask chunk_173,
  chunkMask chunk_174,
  chunkMask chunk_175,
  chunkMask chunk_176,
  chunkMask chunk_177,
  chunkMask chunk_178,
  chunkMask chunk_179,
  chunkMask chunk_180,
  chunkMask chunk_181,
  chunkMask chunk_182,
  chunkMask chunk_183,
  chunkMask chunk_184,
  chunkMask chunk_185,
  chunkMask chunk_186,
  chunkMask chunk_187,
  chunkMask chunk_188,
  chunkMask chunk_189,
  chunkMask chunk_190,
  chunkMask chunk_191,
  chunkMask chunk_192,
  chunkMask chunk_193,
  chunkMask chunk_194,
  chunkMask chunk_195,
  chunkMask chunk_196,
  chunkMask chunk_197,
  chunkMask chunk_198,
  chunkMask chunk_199,
  chunkMask chunk_200,
  chunkMask chunk_201,
  chunkMask chunk_202,
  chunkMask chunk_203,
  chunkMask chunk_204,
  chunkMask chunk_205,
  chunkMask chunk_206,
  chunkMask chunk_207,
  chunkMask chunk_208,
  chunkMask chunk_209,
  chunkMask chunk_210,
  chunkMask chunk_211,
  chunkMask chunk_212,
  chunkMask chunk_213,
  chunkMask chunk_214,
  chunkMask chunk_215,
  chunkMask chunk_216,
  chunkMask chunk_217,
  chunkMask chunk_218,
  chunkMask chunk_219,
  chunkMask chunk_220,
  chunkMask chunk_221,
  chunkMask chunk_222,
  chunkMask chunk_223,
  chunkMask chunk_224,
  chunkMask chunk_225,
  chunkMask chunk_226,
  chunkMask chunk_227,
  chunkMask chunk_228,
  chunkMask chunk_229,
  chunkMask chunk_230,
  chunkMask chunk_231,
  chunkMask chunk_232,
  chunkMask chunk_233,
  chunkMask chunk_234,
  chunkMask chunk_235,
  chunkMask chunk_236,
  chunkMask chunk_237,
  chunkMask chunk_238,
  chunkMask chunk_239,
  chunkMask chunk_240,
  chunkMask chunk_241,
  chunkMask chunk_242,
  chunkMask chunk_243,
  chunkMask chunk_244,
  chunkMask chunk_245,
  chunkMask chunk_246,
  chunkMask chunk_247,
  chunkMask chunk_248,
  chunkMask chunk_249,
  chunkMask chunk_250,
  chunkMask chunk_251,
  chunkMask chunk_252,
  chunkMask chunk_253,
  chunkMask chunk_254,
  chunkMask chunk_255,
  chunkMask chunk_256,
  chunkMask chunk_257,
  chunkMask chunk_258,
  chunkMask chunk_259,
  chunkMask chunk_260,
  chunkMask chunk_261,
  chunkMask chunk_262,
  chunkMask chunk_263,
  chunkMask chunk_264,
  chunkMask chunk_265,
  chunkMask chunk_266,
  chunkMask chunk_267,
  chunkMask chunk_268,
  chunkMask chunk_269,
  chunkMask chunk_270,
  chunkMask chunk_271,
  chunkMask chunk_272,
  chunkMask chunk_273,
  chunkMask chunk_274,
  chunkMask chunk_275,
  chunkMask chunk_276,
  chunkMask chunk_277,
  chunkMask chunk_278,
  chunkMask chunk_279,
  chunkMask chunk_280,
  chunkMask chunk_281,
  chunkMask chunk_282,
  chunkMask chunk_283,
  chunkMask chunk_284,
  chunkMask chunk_285,
  chunkMask chunk_286,
  chunkMask chunk_287,
  chunkMask chunk_288,
  chunkMask chunk_289,
  chunkMask chunk_290,
  chunkMask chunk_291,
  chunkMask chunk_292,
  chunkMask chunk_293,
  chunkMask chunk_294,
  chunkMask chunk_295,
  chunkMask chunk_296,
  chunkMask chunk_297,
  chunkMask chunk_298,
  chunkMask chunk_299,
  chunkMask chunk_300,
  chunkMask chunk_301,
  chunkMask chunk_302,
  chunkMask chunk_303,
  chunkMask chunk_304,
  chunkMask chunk_305,
  chunkMask chunk_306,
  chunkMask chunk_307,
  chunkMask chunk_308,
  chunkMask chunk_309,
  chunkMask chunk_310,
  chunkMask chunk_311,
  chunkMask chunk_312,
  chunkMask chunk_313,
  chunkMask chunk_314,
  chunkMask chunk_315,
  chunkMask chunk_316,
  chunkMask chunk_317,
  chunkMask chunk_318,
  chunkMask chunk_319,
  chunkMask chunk_320,
  chunkMask chunk_321,
  chunkMask chunk_322,
  chunkMask chunk_323,
  chunkMask chunk_324,
  chunkMask chunk_325,
  chunkMask chunk_326,
  chunkMask chunk_327,
  chunkMask chunk_328,
  chunkMask chunk_329,
  chunkMask chunk_330,
  chunkMask chunk_331,
  chunkMask chunk_332,
  chunkMask chunk_333,
  chunkMask chunk_334,
  chunkMask chunk_335,
  chunkMask chunk_336,
  chunkMask chunk_337,
  chunkMask chunk_338,
  chunkMask chunk_339,
  chunkMask chunk_340,
  chunkMask chunk_341,
  chunkMask chunk_342,
  chunkMask chunk_343,
  chunkMask chunk_344,
  chunkMask chunk_345,
  chunkMask chunk_346,
  chunkMask chunk_347,
  chunkMask chunk_348,
  chunkMask chunk_349,
  chunkMask chunk_350,
  chunkMask chunk_351,
  chunkMask chunk_352,
  chunkMask chunk_353,
  chunkMask chunk_354,
  chunkMask chunk_355,
  chunkMask chunk_356,
  chunkMask chunk_357,
  chunkMask chunk_358,
  chunkMask chunk_359,
  chunkMask chunk_360,
  chunkMask chunk_361,
  chunkMask chunk_362,
  chunkMask chunk_363,
  chunkMask chunk_364,
  chunkMask chunk_365,
  chunkMask chunk_366,
  chunkMask chunk_367,
  chunkMask chunk_368,
  chunkMask chunk_369,
  chunkMask chunk_370,
  chunkMask chunk_371,
  chunkMask chunk_372,
  chunkMask chunk_373,
  chunkMask chunk_374,
  chunkMask chunk_375,
  chunkMask chunk_376,
  chunkMask chunk_377,
  chunkMask chunk_378,
  chunkMask chunk_379,
  chunkMask chunk_380,
  chunkMask chunk_381,
  chunkMask chunk_382,
  chunkMask chunk_383,
  chunkMask chunk_384,
  chunkMask chunk_385,
  chunkMask chunk_386,
  chunkMask chunk_387,
  chunkMask chunk_388,
  chunkMask chunk_389,
  chunkMask chunk_390,
  chunkMask chunk_391,
  chunkMask chunk_392,
  chunkMask chunk_393,
  chunkMask chunk_394,
  chunkMask chunk_395,
  chunkMask chunk_396,
  chunkMask chunk_397,
  chunkMask chunk_398,
  chunkMask chunk_399,
  chunkMask chunk_400,
  chunkMask chunk_401,
  chunkMask chunk_402,
  chunkMask chunk_403,
  chunkMask chunk_404,
  chunkMask chunk_405,
  chunkMask chunk_406,
  chunkMask chunk_407,
  chunkMask chunk_408,
  chunkMask chunk_409,
  chunkMask chunk_410,
  chunkMask chunk_411,
  chunkMask chunk_412,
  chunkMask chunk_413,
  chunkMask chunk_414,
  chunkMask chunk_415,
  chunkMask chunk_416,
  chunkMask chunk_417,
  chunkMask chunk_418,
  chunkMask chunk_419,
  chunkMask chunk_420,
  chunkMask chunk_421,
  chunkMask chunk_422,
  chunkMask chunk_423,
  chunkMask chunk_424,
  chunkMask chunk_425,
  chunkMask chunk_426,
  chunkMask chunk_427,
  chunkMask chunk_428,
  chunkMask chunk_429,
  chunkMask chunk_430,
  chunkMask chunk_431,
  chunkMask chunk_432,
  chunkMask chunk_433,
  chunkMask chunk_434,
  chunkMask chunk_435,
  chunkMask chunk_436,
  chunkMask chunk_437,
  chunkMask chunk_438,
  chunkMask chunk_439,
  chunkMask chunk_440,
  chunkMask chunk_441,
  chunkMask chunk_442,
  chunkMask chunk_443,
  chunkMask chunk_444,
  chunkMask chunk_445,
  chunkMask chunk_446,
  chunkMask chunk_447,
  chunkMask chunk_448,
  chunkMask chunk_449,
  chunkMask chunk_450,
  chunkMask chunk_451,
  chunkMask chunk_452,
  chunkMask chunk_453,
  chunkMask chunk_454,
  chunkMask chunk_455,
  chunkMask chunk_456,
  chunkMask chunk_457,
  chunkMask chunk_458,
  chunkMask chunk_459,
  chunkMask chunk_460,
  chunkMask chunk_461,
  chunkMask chunk_462,
  chunkMask chunk_463,
  chunkMask chunk_464,
  chunkMask chunk_465,
  chunkMask chunk_466,
  chunkMask chunk_467,
  chunkMask chunk_468,
  chunkMask chunk_469,
  chunkMask chunk_470,
  chunkMask chunk_471,
  chunkMask chunk_472,
  chunkMask chunk_473,
  chunkMask chunk_474,
  chunkMask chunk_475,
  chunkMask chunk_476,
  chunkMask chunk_477,
  chunkMask chunk_478,
  chunkMask chunk_479,
  chunkMask chunk_480,
  chunkMask chunk_481,
  chunkMask chunk_482,
  chunkMask chunk_483,
  chunkMask chunk_484,
  chunkMask chunk_485,
  chunkMask chunk_486,
  chunkMask chunk_487,
  chunkMask chunk_488,
  chunkMask chunk_489,
  chunkMask chunk_490,
  chunkMask chunk_491,
  chunkMask chunk_492,
  chunkMask chunk_493,
  chunkMask chunk_494,
  chunkMask chunk_495,
  chunkMask chunk_496,
  chunkMask chunk_497,
  chunkMask chunk_498,
  chunkMask chunk_499
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem coverage : (unionMasks masks).bits &&& (2^1000001-1) = 2^1000001-1 := by
  decide +kernel

/-- Every prime from 829 through one million has a witness parameter at most 78. -/
theorem finite_jacobi (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) : Good p :=
  finite_of_coverage masks coverage p hp hlo hhi
end A344620Bits

/-- Finite H1 of the reduction by OriRune (codex-hard), upstream PR 119934. -/
theorem OMA.solution : OMA.R_oeis_a344620_R1.H1 := by
  intro p hp hlo hhi
  obtain ⟨a, ha, _, hs⟩ := A344620Bits.finite_jacobi p hp hlo hhi
  exact ⟨a, ha, hs⟩
