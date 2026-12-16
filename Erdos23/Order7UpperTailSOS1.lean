module

public import Erdos23.RationalLDLT

public section

namespace Erdos23

set_option maxHeartbeats 4000000

/-- Kernel-verified LDL^T PSD proofs for order-7 upper-tail SOS blocks (1,0), (5,0), (5,1), (5,3), (5,4), (5,9)-(5,11), (5,13). -/

def o7UpperBlock1_0_S : ℤ := 1962174853707896891855022661228449624594131719927593868376663690279724732906433975368607055818206852824766688599752643062178833032144151873814642669998426721146820
def o7UpperBlock1_0_Q_data : Array (Array ℤ) := #[
  #[1244668, -136425, -694037, 199550, -207649, -1966254, -1460660, 1617564, -521064, -411787, 1692704, -893484],
  #[-136425, 333546, -139962, 205562, -106727, 101941, 1517964, -411801, -698743, 326410, 313371, -227091],
  #[-694037, -139962, 533499, -265495, 203592, 1173418, -106286, -742953, 803095, 38884, -1282175, 718613],
  #[199550, 205562, -265495, 194367, -125733, -396318, 735182, 91923, -623135, 134779, 627544, -375278],
  #[-207649, -106727, 203592, -125733, 87278, 374194, -308209, -174547, 394140, -45624, -485172, 281165],
  #[-1966254, 101941, 1173418, -396318, 374194, 3146680, 1823400, -2471744, 1092611, 550245, -2851903, 1527349],
  #[-1460660, 1517964, -106286, 735182, -308209, 1823400, 7501563, -2897763, -2610081, 1682084, 139949, -336760],
  #[1617564, -411801, -742953, 91923, -174547, -2471744, -2897763, 2274804, -120809, -742198, 1832607, -921929],
  #[-521064, -698743, 803095, -623135, 394140, 1092611, -2610081, -120809, 2011434, -494943, -1892294, 1145172],
  #[-411787, 326410, 38884, 134779, -45624, 550245, 1682084, -742198, -494943, 384575, -119542, 8643],
  #[1692704, 313371, -1282175, 627544, -485172, -2851903, 139949, 1832607, -1892294, -119542, 3083310, -1724095],
  #[-893484, -227091, 718613, -375278, 281165, 1527349, -336760, -921929, 1145172, 8643, -1724095, 972986],
]
def o7UpperBlock1_0_L_data : Array (Array ℤ) := #[
  #[1244668, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-136425, 396542252103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-694037, -268890220341, 1142981581477, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[199550, 283080052166, -540649807581, 47129316639610, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-207649, -161168196461, 241008651107, -14031141408658, 148055078176903, 0, 0, 0, 0, 0, 0, 0],
  #[-1966254, -141363501362, 640245386909, -488512179733, 7266480322653, 4515996803509619, 0, 0, 0, 0, 0, 0],
  #[-1460660, 1690090675452, -1490505576018, 51491026087020, -73350540805635, 1996049945702790, 360470836892789230, 0, 0, 0, 0, 0],
  #[1617564, -291879358368, -22498842324, -19676527766337, 14140790976427, -2653451529246715, -68502108407563647, 2371056850388009499, 0, 0, 0, 0],
  #[-521064, -940789208524, 1257795882698, -27678822091145, 18042664342790, 1113020839989037, -173191985893196028, -439895157935394014, 21540623477844419468, 0, 0, 0],
  #[-411787, 350094040405, -367495460354, 9782630822357, -38509483233842, 414700478997353, 72542128214845059, -349907095089928573, -613321570126660400, 27960491897478571532, 0, 0],
  #[1692704, 620969999028, -1188018213302, 19358046271956, -39534866134201, -2406323966658172, 68522500913571504, 783689080610528152, -3801199412269079272, 6040103618516693265, 215521271262849977337, 0],
  #[-893484, -404546455488, 624704789980, -13723246163316, 36350122796536, 1325667884226182, -50745307881642890, -128708675199191750, -469695382496435857, -4709453277171452131, -67842103714255495787, 1],
]
def o7UpperBlock1_0_D_data : Array ℤ := #[
  1576464449723056181933674410548394933101945032673446950011299149877497238545888522375932421993822330794048443922196636422065027004907454737982050370057257615, 3975527050049579321445341820572312494919196771235287387670518774749465549377808977566451348302923951515883550578263803052452164140392489200675705, 12987640525064790920841870390685433949194417006807313664369696583137902804999056756877422968146658603810133566252110621326636955084997374660, 12141883911771481146016889132178065444823004409598663926739762485333645278159000996542706245173626259077433664662353414935952037929505302, 562410280544570028744507918890173234144234503964695064280341783402057529421522901290080321013703400379285809467022946828101066247333708, 1467340066126581079828544808087825884022092876672668550718798851733458491776862584116068420717942839979313612271640559575163360147130, 1205352144850965267687614694604933046111718800576469703281343034542056239416033422215162662777782727420877323409916803598248316186, 2295755343175195286657142210606377642699841626705818210777364584449325906806819728658951592461828626440182984971856693675333866, 38418240340472670269149887801328533427297760248184201253666082423233310187506473994698133439701929907288548194253520578576385, 13031506351623978695511355412308530987384120967250654869415797960302557008892146495361943591145001695868027222105855310784905, 325613766595594948890552104832517916392657302135354064338079001207873873408632442899048411235529536000417719893454002094355, 13796590787694361645764468779417622610534755362590284732526843827033485635032851659611678449894591700328276623365413002067950205821493403541465480617291565328198195
]
def o7UpperBlock1_0_Q (i j : Fin 12) : ℤ := (o7UpperBlock1_0_Q_data[i.val]!).getD j.val 0
def o7UpperBlock1_0_L (i : Fin 12) (k : Fin 12) : ℤ := (o7UpperBlock1_0_L_data[i.val]!).getD k.val 0
def o7UpperBlock1_0_D (k : Fin 12) : ℤ := o7UpperBlock1_0_D_data.getD k.val 0
theorem o7UpperBlock1_0_S_pos : 0 < o7UpperBlock1_0_S := by decide
theorem o7UpperBlock1_0_Q_symm : ∀ i j : Fin 12, o7UpperBlock1_0_Q i j = o7UpperBlock1_0_Q j i := by decide
theorem o7UpperBlock1_0_D_nonneg : ∀ k : Fin 12, 0 ≤ o7UpperBlock1_0_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock1_0_ldlt_rows_0_8 : ∀ i j : Fin 12, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock1_0_S * o7UpperBlock1_0_Q i j = ∑ k : Fin 12, o7UpperBlock1_0_L i k * o7UpperBlock1_0_D k * o7UpperBlock1_0_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock1_0_ldlt_rows_8_12 : ∀ i j : Fin 12, 8 ≤ i.val → i.val < 12 → i.val ≤ j.val → o7UpperBlock1_0_S * o7UpperBlock1_0_Q i j = ∑ k : Fin 12, o7UpperBlock1_0_L i k * o7UpperBlock1_0_D k * o7UpperBlock1_0_L j k := by decide
theorem o7UpperBlock1_0_ldlt_eq : ∀ i j : Fin 12, i.val ≤ j.val → o7UpperBlock1_0_S * o7UpperBlock1_0_Q i j = ∑ k : Fin 12, o7UpperBlock1_0_L i k * o7UpperBlock1_0_D k * o7UpperBlock1_0_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock1_0_ldlt_rows_0_8 i j (by omega) h0 hij
  exact o7UpperBlock1_0_ldlt_rows_8_12 i j (by omega) i.isLt hij
theorem o7UpperBlock1_0_psd : ∀ v : Fin 12 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock1_0_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock1_0_S o7UpperBlock1_0_S_pos o7UpperBlock1_0_Q o7UpperBlock1_0_Q_symm o7UpperBlock1_0_L o7UpperBlock1_0_D o7UpperBlock1_0_D_nonneg o7UpperBlock1_0_ldlt_eq

def o7UpperBlock5_0_S : ℤ := 1
def o7UpperBlock5_0_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_0_L_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  #[0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  #[0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_0_D_data : Array ℤ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1
]
def o7UpperBlock5_0_Q (i j : Fin 32) : ℤ := (o7UpperBlock5_0_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_0_L (i : Fin 32) (k : Fin 10) : ℤ := (o7UpperBlock5_0_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_0_D (k : Fin 10) : ℤ := o7UpperBlock5_0_D_data.getD k.val 0
theorem o7UpperBlock5_0_S_pos : 0 < o7UpperBlock5_0_S := by decide
theorem o7UpperBlock5_0_Q_symm : ∀ i j : Fin 32, o7UpperBlock5_0_Q i j = o7UpperBlock5_0_Q j i := by decide
theorem o7UpperBlock5_0_D_nonneg : ∀ k : Fin 10, 0 ≤ o7UpperBlock5_0_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_0_ldlt_rows_0_8 : ∀ i j : Fin 32, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_0_S * o7UpperBlock5_0_Q i j = ∑ k : Fin 10, o7UpperBlock5_0_L i k * o7UpperBlock5_0_D k * o7UpperBlock5_0_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_0_ldlt_rows_8_16 : ∀ i j : Fin 32, 8 ≤ i.val → i.val < 16 → i.val ≤ j.val → o7UpperBlock5_0_S * o7UpperBlock5_0_Q i j = ∑ k : Fin 10, o7UpperBlock5_0_L i k * o7UpperBlock5_0_D k * o7UpperBlock5_0_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_0_ldlt_rows_16_24 : ∀ i j : Fin 32, 16 ≤ i.val → i.val < 24 → i.val ≤ j.val → o7UpperBlock5_0_S * o7UpperBlock5_0_Q i j = ∑ k : Fin 10, o7UpperBlock5_0_L i k * o7UpperBlock5_0_D k * o7UpperBlock5_0_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_0_ldlt_rows_24_32 : ∀ i j : Fin 32, 24 ≤ i.val → i.val < 32 → i.val ≤ j.val → o7UpperBlock5_0_S * o7UpperBlock5_0_Q i j = ∑ k : Fin 10, o7UpperBlock5_0_L i k * o7UpperBlock5_0_D k * o7UpperBlock5_0_L j k := by decide
theorem o7UpperBlock5_0_ldlt_eq : ∀ i j : Fin 32, i.val ≤ j.val → o7UpperBlock5_0_S * o7UpperBlock5_0_Q i j = ∑ k : Fin 10, o7UpperBlock5_0_L i k * o7UpperBlock5_0_D k * o7UpperBlock5_0_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_0_ldlt_rows_0_8 i j (by omega) h0 hij
  by_cases h1 : i.val < 16
  · exact o7UpperBlock5_0_ldlt_rows_8_16 i j (by omega) h1 hij
  by_cases h2 : i.val < 24
  · exact o7UpperBlock5_0_ldlt_rows_16_24 i j (by omega) h2 hij
  exact o7UpperBlock5_0_ldlt_rows_24_32 i j (by omega) i.isLt hij
theorem o7UpperBlock5_0_psd : ∀ v : Fin 32 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_0_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_0_S o7UpperBlock5_0_S_pos o7UpperBlock5_0_Q o7UpperBlock5_0_Q_symm o7UpperBlock5_0_L o7UpperBlock5_0_D o7UpperBlock5_0_D_nonneg o7UpperBlock5_0_ldlt_eq

def o7UpperBlock5_1_S : ℤ := 1
def o7UpperBlock5_1_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_1_L_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_1_D_data : Array ℤ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
]
def o7UpperBlock5_1_Q (i j : Fin 24) : ℤ := (o7UpperBlock5_1_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_1_L (i : Fin 24) (k : Fin 13) : ℤ := (o7UpperBlock5_1_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_1_D (k : Fin 13) : ℤ := o7UpperBlock5_1_D_data.getD k.val 0
theorem o7UpperBlock5_1_S_pos : 0 < o7UpperBlock5_1_S := by decide
theorem o7UpperBlock5_1_Q_symm : ∀ i j : Fin 24, o7UpperBlock5_1_Q i j = o7UpperBlock5_1_Q j i := by decide
theorem o7UpperBlock5_1_D_nonneg : ∀ k : Fin 13, 0 ≤ o7UpperBlock5_1_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_1_ldlt_rows_0_8 : ∀ i j : Fin 24, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_1_S * o7UpperBlock5_1_Q i j = ∑ k : Fin 13, o7UpperBlock5_1_L i k * o7UpperBlock5_1_D k * o7UpperBlock5_1_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_1_ldlt_rows_8_16 : ∀ i j : Fin 24, 8 ≤ i.val → i.val < 16 → i.val ≤ j.val → o7UpperBlock5_1_S * o7UpperBlock5_1_Q i j = ∑ k : Fin 13, o7UpperBlock5_1_L i k * o7UpperBlock5_1_D k * o7UpperBlock5_1_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_1_ldlt_rows_16_24 : ∀ i j : Fin 24, 16 ≤ i.val → i.val < 24 → i.val ≤ j.val → o7UpperBlock5_1_S * o7UpperBlock5_1_Q i j = ∑ k : Fin 13, o7UpperBlock5_1_L i k * o7UpperBlock5_1_D k * o7UpperBlock5_1_L j k := by decide
theorem o7UpperBlock5_1_ldlt_eq : ∀ i j : Fin 24, i.val ≤ j.val → o7UpperBlock5_1_S * o7UpperBlock5_1_Q i j = ∑ k : Fin 13, o7UpperBlock5_1_L i k * o7UpperBlock5_1_D k * o7UpperBlock5_1_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_1_ldlt_rows_0_8 i j (by omega) h0 hij
  by_cases h1 : i.val < 16
  · exact o7UpperBlock5_1_ldlt_rows_8_16 i j (by omega) h1 hij
  exact o7UpperBlock5_1_ldlt_rows_16_24 i j (by omega) i.isLt hij
theorem o7UpperBlock5_1_psd : ∀ v : Fin 24 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_1_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_1_S o7UpperBlock5_1_S_pos o7UpperBlock5_1_Q o7UpperBlock5_1_Q_symm o7UpperBlock5_1_L o7UpperBlock5_1_D o7UpperBlock5_1_D_nonneg o7UpperBlock5_1_ldlt_eq

def o7UpperBlock5_3_S : ℤ := 1
def o7UpperBlock5_3_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_3_L_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, -1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_3_D_data : Array ℤ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1
]
def o7UpperBlock5_3_Q (i j : Fin 18) : ℤ := (o7UpperBlock5_3_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_3_L (i : Fin 18) (k : Fin 9) : ℤ := (o7UpperBlock5_3_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_3_D (k : Fin 9) : ℤ := o7UpperBlock5_3_D_data.getD k.val 0
theorem o7UpperBlock5_3_S_pos : 0 < o7UpperBlock5_3_S := by decide
theorem o7UpperBlock5_3_Q_symm : ∀ i j : Fin 18, o7UpperBlock5_3_Q i j = o7UpperBlock5_3_Q j i := by decide
theorem o7UpperBlock5_3_D_nonneg : ∀ k : Fin 9, 0 ≤ o7UpperBlock5_3_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_3_ldlt_rows_0_8 : ∀ i j : Fin 18, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_3_S * o7UpperBlock5_3_Q i j = ∑ k : Fin 9, o7UpperBlock5_3_L i k * o7UpperBlock5_3_D k * o7UpperBlock5_3_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_3_ldlt_rows_8_16 : ∀ i j : Fin 18, 8 ≤ i.val → i.val < 16 → i.val ≤ j.val → o7UpperBlock5_3_S * o7UpperBlock5_3_Q i j = ∑ k : Fin 9, o7UpperBlock5_3_L i k * o7UpperBlock5_3_D k * o7UpperBlock5_3_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_3_ldlt_rows_16_18 : ∀ i j : Fin 18, 16 ≤ i.val → i.val < 18 → i.val ≤ j.val → o7UpperBlock5_3_S * o7UpperBlock5_3_Q i j = ∑ k : Fin 9, o7UpperBlock5_3_L i k * o7UpperBlock5_3_D k * o7UpperBlock5_3_L j k := by decide
theorem o7UpperBlock5_3_ldlt_eq : ∀ i j : Fin 18, i.val ≤ j.val → o7UpperBlock5_3_S * o7UpperBlock5_3_Q i j = ∑ k : Fin 9, o7UpperBlock5_3_L i k * o7UpperBlock5_3_D k * o7UpperBlock5_3_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_3_ldlt_rows_0_8 i j (by omega) h0 hij
  by_cases h1 : i.val < 16
  · exact o7UpperBlock5_3_ldlt_rows_8_16 i j (by omega) h1 hij
  exact o7UpperBlock5_3_ldlt_rows_16_18 i j (by omega) i.isLt hij
theorem o7UpperBlock5_3_psd : ∀ v : Fin 18 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_3_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_3_S o7UpperBlock5_3_S_pos o7UpperBlock5_3_Q o7UpperBlock5_3_Q_symm o7UpperBlock5_3_L o7UpperBlock5_3_D o7UpperBlock5_3_D_nonneg o7UpperBlock5_3_ldlt_eq

def o7UpperBlock5_4_S : ℤ := 1
def o7UpperBlock5_4_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_4_L_data : Array (Array ℤ) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
]
def o7UpperBlock5_4_D_data : Array ℤ := #[
  
]
def o7UpperBlock5_4_Q (i j : Fin 17) : ℤ := (o7UpperBlock5_4_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_4_L (i : Fin 17) (k : Fin 0) : ℤ := (o7UpperBlock5_4_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_4_D (k : Fin 0) : ℤ := o7UpperBlock5_4_D_data.getD k.val 0
theorem o7UpperBlock5_4_S_pos : 0 < o7UpperBlock5_4_S := by decide
theorem o7UpperBlock5_4_Q_symm : ∀ i j : Fin 17, o7UpperBlock5_4_Q i j = o7UpperBlock5_4_Q j i := by decide
theorem o7UpperBlock5_4_D_nonneg : ∀ k : Fin 0, 0 ≤ o7UpperBlock5_4_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_4_ldlt_rows_0_8 : ∀ i j : Fin 17, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_4_S * o7UpperBlock5_4_Q i j = ∑ k : Fin 0, o7UpperBlock5_4_L i k * o7UpperBlock5_4_D k * o7UpperBlock5_4_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_4_ldlt_rows_8_16 : ∀ i j : Fin 17, 8 ≤ i.val → i.val < 16 → i.val ≤ j.val → o7UpperBlock5_4_S * o7UpperBlock5_4_Q i j = ∑ k : Fin 0, o7UpperBlock5_4_L i k * o7UpperBlock5_4_D k * o7UpperBlock5_4_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_4_ldlt_rows_16_17 : ∀ i j : Fin 17, 16 ≤ i.val → i.val < 17 → i.val ≤ j.val → o7UpperBlock5_4_S * o7UpperBlock5_4_Q i j = ∑ k : Fin 0, o7UpperBlock5_4_L i k * o7UpperBlock5_4_D k * o7UpperBlock5_4_L j k := by decide
theorem o7UpperBlock5_4_ldlt_eq : ∀ i j : Fin 17, i.val ≤ j.val → o7UpperBlock5_4_S * o7UpperBlock5_4_Q i j = ∑ k : Fin 0, o7UpperBlock5_4_L i k * o7UpperBlock5_4_D k * o7UpperBlock5_4_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_4_ldlt_rows_0_8 i j (by omega) h0 hij
  by_cases h1 : i.val < 16
  · exact o7UpperBlock5_4_ldlt_rows_8_16 i j (by omega) h1 hij
  exact o7UpperBlock5_4_ldlt_rows_16_17 i j (by omega) i.isLt hij
theorem o7UpperBlock5_4_psd : ∀ v : Fin 17 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_4_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_4_S o7UpperBlock5_4_S_pos o7UpperBlock5_4_Q o7UpperBlock5_4_Q_symm o7UpperBlock5_4_L o7UpperBlock5_4_D o7UpperBlock5_4_D_nonneg o7UpperBlock5_4_ldlt_eq

def o7UpperBlock5_9_S : ℤ := 1
def o7UpperBlock5_9_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_9_L_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_9_D_data : Array ℤ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1
]
def o7UpperBlock5_9_Q (i j : Fin 14) : ℤ := (o7UpperBlock5_9_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_9_L (i : Fin 14) (k : Fin 9) : ℤ := (o7UpperBlock5_9_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_9_D (k : Fin 9) : ℤ := o7UpperBlock5_9_D_data.getD k.val 0
theorem o7UpperBlock5_9_S_pos : 0 < o7UpperBlock5_9_S := by decide
theorem o7UpperBlock5_9_Q_symm : ∀ i j : Fin 14, o7UpperBlock5_9_Q i j = o7UpperBlock5_9_Q j i := by decide
theorem o7UpperBlock5_9_D_nonneg : ∀ k : Fin 9, 0 ≤ o7UpperBlock5_9_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_9_ldlt_rows_0_8 : ∀ i j : Fin 14, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_9_S * o7UpperBlock5_9_Q i j = ∑ k : Fin 9, o7UpperBlock5_9_L i k * o7UpperBlock5_9_D k * o7UpperBlock5_9_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_9_ldlt_rows_8_14 : ∀ i j : Fin 14, 8 ≤ i.val → i.val < 14 → i.val ≤ j.val → o7UpperBlock5_9_S * o7UpperBlock5_9_Q i j = ∑ k : Fin 9, o7UpperBlock5_9_L i k * o7UpperBlock5_9_D k * o7UpperBlock5_9_L j k := by decide
theorem o7UpperBlock5_9_ldlt_eq : ∀ i j : Fin 14, i.val ≤ j.val → o7UpperBlock5_9_S * o7UpperBlock5_9_Q i j = ∑ k : Fin 9, o7UpperBlock5_9_L i k * o7UpperBlock5_9_D k * o7UpperBlock5_9_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_9_ldlt_rows_0_8 i j (by omega) h0 hij
  exact o7UpperBlock5_9_ldlt_rows_8_14 i j (by omega) i.isLt hij
theorem o7UpperBlock5_9_psd : ∀ v : Fin 14 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_9_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_9_S o7UpperBlock5_9_S_pos o7UpperBlock5_9_Q o7UpperBlock5_9_Q_symm o7UpperBlock5_9_L o7UpperBlock5_9_D o7UpperBlock5_9_D_nonneg o7UpperBlock5_9_ldlt_eq

def o7UpperBlock5_10_S : ℤ := 1
def o7UpperBlock5_10_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_10_L_data : Array (Array ℤ) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
]
def o7UpperBlock5_10_D_data : Array ℤ := #[
  
]
def o7UpperBlock5_10_Q (i j : Fin 12) : ℤ := (o7UpperBlock5_10_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_10_L (i : Fin 12) (k : Fin 0) : ℤ := (o7UpperBlock5_10_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_10_D (k : Fin 0) : ℤ := o7UpperBlock5_10_D_data.getD k.val 0
theorem o7UpperBlock5_10_S_pos : 0 < o7UpperBlock5_10_S := by decide
theorem o7UpperBlock5_10_Q_symm : ∀ i j : Fin 12, o7UpperBlock5_10_Q i j = o7UpperBlock5_10_Q j i := by decide
theorem o7UpperBlock5_10_D_nonneg : ∀ k : Fin 0, 0 ≤ o7UpperBlock5_10_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_10_ldlt_rows_0_8 : ∀ i j : Fin 12, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_10_S * o7UpperBlock5_10_Q i j = ∑ k : Fin 0, o7UpperBlock5_10_L i k * o7UpperBlock5_10_D k * o7UpperBlock5_10_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_10_ldlt_rows_8_12 : ∀ i j : Fin 12, 8 ≤ i.val → i.val < 12 → i.val ≤ j.val → o7UpperBlock5_10_S * o7UpperBlock5_10_Q i j = ∑ k : Fin 0, o7UpperBlock5_10_L i k * o7UpperBlock5_10_D k * o7UpperBlock5_10_L j k := by decide
theorem o7UpperBlock5_10_ldlt_eq : ∀ i j : Fin 12, i.val ≤ j.val → o7UpperBlock5_10_S * o7UpperBlock5_10_Q i j = ∑ k : Fin 0, o7UpperBlock5_10_L i k * o7UpperBlock5_10_D k * o7UpperBlock5_10_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_10_ldlt_rows_0_8 i j (by omega) h0 hij
  exact o7UpperBlock5_10_ldlt_rows_8_12 i j (by omega) i.isLt hij
theorem o7UpperBlock5_10_psd : ∀ v : Fin 12 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_10_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_10_S o7UpperBlock5_10_S_pos o7UpperBlock5_10_Q o7UpperBlock5_10_Q_symm o7UpperBlock5_10_L o7UpperBlock5_10_D o7UpperBlock5_10_D_nonneg o7UpperBlock5_10_ldlt_eq

def o7UpperBlock5_11_S : ℤ := 1
def o7UpperBlock5_11_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]
def o7UpperBlock5_11_L_data : Array (Array ℤ) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
]
def o7UpperBlock5_11_D_data : Array ℤ := #[
  
]
def o7UpperBlock5_11_Q (i j : Fin 11) : ℤ := (o7UpperBlock5_11_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_11_L (i : Fin 11) (k : Fin 0) : ℤ := (o7UpperBlock5_11_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_11_D (k : Fin 0) : ℤ := o7UpperBlock5_11_D_data.getD k.val 0
theorem o7UpperBlock5_11_S_pos : 0 < o7UpperBlock5_11_S := by decide
theorem o7UpperBlock5_11_Q_symm : ∀ i j : Fin 11, o7UpperBlock5_11_Q i j = o7UpperBlock5_11_Q j i := by decide
theorem o7UpperBlock5_11_D_nonneg : ∀ k : Fin 0, 0 ≤ o7UpperBlock5_11_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_11_ldlt_rows_0_8 : ∀ i j : Fin 11, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_11_S * o7UpperBlock5_11_Q i j = ∑ k : Fin 0, o7UpperBlock5_11_L i k * o7UpperBlock5_11_D k * o7UpperBlock5_11_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_11_ldlt_rows_8_11 : ∀ i j : Fin 11, 8 ≤ i.val → i.val < 11 → i.val ≤ j.val → o7UpperBlock5_11_S * o7UpperBlock5_11_Q i j = ∑ k : Fin 0, o7UpperBlock5_11_L i k * o7UpperBlock5_11_D k * o7UpperBlock5_11_L j k := by decide
theorem o7UpperBlock5_11_ldlt_eq : ∀ i j : Fin 11, i.val ≤ j.val → o7UpperBlock5_11_S * o7UpperBlock5_11_Q i j = ∑ k : Fin 0, o7UpperBlock5_11_L i k * o7UpperBlock5_11_D k * o7UpperBlock5_11_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_11_ldlt_rows_0_8 i j (by omega) h0 hij
  exact o7UpperBlock5_11_ldlt_rows_8_11 i j (by omega) i.isLt hij
theorem o7UpperBlock5_11_psd : ∀ v : Fin 11 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_11_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_11_S o7UpperBlock5_11_S_pos o7UpperBlock5_11_Q o7UpperBlock5_11_Q_symm o7UpperBlock5_11_L o7UpperBlock5_11_D o7UpperBlock5_11_D_nonneg o7UpperBlock5_11_ldlt_eq

def o7UpperBlock5_13_S : ℤ := 1
def o7UpperBlock5_13_Q_data : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
]
def o7UpperBlock5_13_L_data : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
]
def o7UpperBlock5_13_D_data : Array ℤ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
]
def o7UpperBlock5_13_Q (i j : Fin 11) : ℤ := (o7UpperBlock5_13_Q_data[i.val]!).getD j.val 0
def o7UpperBlock5_13_L (i : Fin 11) (k : Fin 11) : ℤ := (o7UpperBlock5_13_L_data[i.val]!).getD k.val 0
def o7UpperBlock5_13_D (k : Fin 11) : ℤ := o7UpperBlock5_13_D_data.getD k.val 0
theorem o7UpperBlock5_13_S_pos : 0 < o7UpperBlock5_13_S := by decide
theorem o7UpperBlock5_13_Q_symm : ∀ i j : Fin 11, o7UpperBlock5_13_Q i j = o7UpperBlock5_13_Q j i := by decide
theorem o7UpperBlock5_13_D_nonneg : ∀ k : Fin 11, 0 ≤ o7UpperBlock5_13_D k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_13_ldlt_rows_0_8 : ∀ i j : Fin 11, 0 ≤ i.val → i.val < 8 → i.val ≤ j.val → o7UpperBlock5_13_S * o7UpperBlock5_13_Q i j = ∑ k : Fin 11, o7UpperBlock5_13_L i k * o7UpperBlock5_13_D k * o7UpperBlock5_13_L j k := by decide
set_option maxHeartbeats 1000000 in
theorem o7UpperBlock5_13_ldlt_rows_8_11 : ∀ i j : Fin 11, 8 ≤ i.val → i.val < 11 → i.val ≤ j.val → o7UpperBlock5_13_S * o7UpperBlock5_13_Q i j = ∑ k : Fin 11, o7UpperBlock5_13_L i k * o7UpperBlock5_13_D k * o7UpperBlock5_13_L j k := by decide
theorem o7UpperBlock5_13_ldlt_eq : ∀ i j : Fin 11, i.val ≤ j.val → o7UpperBlock5_13_S * o7UpperBlock5_13_Q i j = ∑ k : Fin 11, o7UpperBlock5_13_L i k * o7UpperBlock5_13_D k * o7UpperBlock5_13_L j k := by
  intro i j hij
  by_cases h0 : i.val < 8
  · exact o7UpperBlock5_13_ldlt_rows_0_8 i j (by omega) h0 hij
  exact o7UpperBlock5_13_ldlt_rows_8_11 i j (by omega) i.isLt hij
theorem o7UpperBlock5_13_psd : ∀ v : Fin 11 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7UpperBlock5_13_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd_triu o7UpperBlock5_13_S o7UpperBlock5_13_S_pos o7UpperBlock5_13_Q o7UpperBlock5_13_Q_symm o7UpperBlock5_13_L o7UpperBlock5_13_D o7UpperBlock5_13_D_nonneg o7UpperBlock5_13_ldlt_eq

end Erdos23
