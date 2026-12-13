import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The finite certificates below are checked by reduction, not an assumption.
   Natural-number bases are allowed to be zero. -/
namespace TaxicabCubeInternal

private def cs (l : List ℕ) : ℕ := (l.map (fun a => a^3)).sum

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, c => (c % 16) :: decode j (c / 16)

private theorem decode_length (j c : ℕ) : (decode j c).length = j := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => simp [decode, ih]

private def table0 : Array ℕ := #[0,1,17,273,4369,69905,1118481,17895697,2,33,529,8465,135441,2167057,34672913,554766609,34,545,8721,139537,2232593,35721489,571543825,9144701201,546,8737,139793,3,49,785,12561,200977]
private theorem check0 : ∀ i : Fin 32, cs (decode 9 (table0[i.val]!)) = 0 + i.val := by
  decide +kernel
private theorem block0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 32) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-0, by omega⟩
  have eqn : 0+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check0 i).trans eqn⟩

private def table32 : Array ℕ := #[8738,139809,2236945,50,801,12817,205073,3281169,139810,2236961,35791377,802,12833,205329,3285265,52564241,2236962,35791393,572662289,12834,205345,3285521,51,817,13073,209169,3346705,205346,3285537,52568593,818,13089]
private theorem check32 : ∀ i : Fin 32, cs (decode 9 (table32[i.val]!)) = 32 + i.val := by
  decide +kernel
private theorem block32 (n : ℕ) (lo : 32 ≤ n) (hi : n < 64) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-32, by omega⟩
  have eqn : 32+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check32 i).trans eqn⟩

private def table64 : Array ℕ := #[4,65,1041,16657,266513,4264209,13090,209441,66,1057,16913,270609,4329745,69275921,209442,3351073,1058,819,13105,209681,3354897,53678353,3351074,53617185,16930,13106,209697,67,1073,17169,274705,4395281]
private theorem check64 : ∀ i : Fin 32, cs (decode 9 (table64[i.val]!)) = 64 + i.val := by
  decide +kernel
private theorem block64 (n : ℕ) (lo : 64 ≤ n) (hi : n < 96) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-64, by omega⟩
  have eqn : 64+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check64 i).trans eqn⟩

private def table96 : Array ℕ := #[270882,209698,3355169,1074,17185,274961,4399377,70390033,4334114,3355170,53682721,17186,13107,209713,3355409,53686545,69345826,53682722,858923553,274978,209714,3355425,1075,17201,275217,4403473,70455569,4399650,3355426,5,81,1297]
private theorem check96 : ∀ i : Fin 32, cs (decode 9 (table96[i.val]!)) = 96 + i.val := by
  decide +kernel
private theorem block96 (n : ℕ) (lo : 96 ≤ n) (hi : n < 128) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-96, by omega⟩
  have eqn : 96+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check96 i).trans eqn⟩

private def table128 : Array ℕ := #[68,1089,17425,278801,4460817,82,1313,21009,1090,17441,279057,4464913,71438609,1314,21025,336401,17442,17203,275249,4403985,70463761,21026,336417,5382673,83,1329,21265,1091,17457,279313,4469009,71504145]
private theorem check128 : ∀ i : Fin 32, cs (decode 9 (table128[i.val]!)) = 128 + i.val := by
  decide +kernel
private theorem block128 (n : ℕ) (lo : 128 ≤ n) (hi : n < 160) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-128, by omega⟩
  have eqn : 128+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check128 i).trans eqn⟩

private def table160 : Array ℕ := #[1330,21281,340497,17458,279329,4469265,71508241,1144131857,21282,340513,5448209,279330,275251,4404017,70464273,1127428369,340514,5448225,87171601,1331,21297,340753,17459,279345,4469521,71512337,1144197393,21298,340769,84,1345,21521]
private theorem check160 : ∀ i : Fin 32, cs (decode 9 (table160[i.val]!)) = 160 + i.val := by
  decide +kernel
private theorem block160 (n : ℕ) (lo : 160 ≤ n) (hi : n < 192) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-160, by omega⟩
  have eqn : 160+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check160 i).trans eqn⟩

private def table192 : Array ℕ := #[1092,17473,279569,340770,5452321,1346,21537,344593,17474,279585,4473361,5452322,87237153,21538,21299,340785,279586,279347,4469553,71512849,1144205585,344610,340786,5452577,6,97,1553,24849,397585,6361361,5452578,87241249]
private theorem check192 : ∀ i : Fin 32, cs (decode 9 (table192[i.val]!)) = 192 + i.val := by
  decide +kernel
private theorem block192 (n : ℕ) (lo : 192 ≤ n) (hi : n < 224) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-192, by omega⟩
  have eqn : 192+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check192 i).trans eqn⟩

private def table224 : Array ℕ := #[98,1569,25105,401681,6426897,102830353,87241250,1395860001,1570,25121,401937,6430993,4469555,71512881,1144206097,18307297553,25122,401953,6431249,99,1585,25361,405777,6492433,401954,6431265,85,1361,21777,1348,21569,345105]
private theorem check224 : ∀ i : Fin 32, cs (decode 9 (table224[i.val]!)) = 224 + i.val := by
  decide +kernel
private theorem block224 (n : ℕ) (lo : 224 ≤ n) (hi : n < 256) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-224, by omega⟩
  have eqn : 224+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check224 i).trans eqn⟩

private def table256 : Array ℕ := #[17476,279617,1362,21793,348689,21570,345121,5521937,279618,4473889,21794,348705,5579281,345122,1587,25393,406289,6500625,348706,5579297,89268753,1363,21809,348945,100,1601,25617,409873,6557969,21810,348961,5583377]
private theorem check256 : ∀ i : Fin 32, cs (decode 9 (table256[i.val]!)) = 256 + i.val := by
  decide +kernel
private theorem block256 (n : ℕ) (lo : 256 ≤ n) (hi : n < 288) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-256, by omega⟩
  have eqn : 256+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check256 i).trans eqn⟩

private def table288 : Array ℕ := #[1602,25633,410129,6562065,104993041,348962,5583393,89334289,25634,25395,406321,6501137,104018193,5583394,89334305,1429348881,21811,348977,5583633,1603,25649,410385,6566161,105058577,348978,5583649,1364,21825,349201,21572,345153,5522449]
private theorem check288 : ∀ i : Fin 32, cs (decode 9 (table288[i.val]!)) = 288 + i.val := by
  decide +kernel
private theorem block288 (n : ℕ) (lo : 288 ≤ n) (hi : n < 320) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-288, by omega⟩
  have eqn : 288+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check288 i).trans eqn⟩

private def table320 : Array ℕ := #[279620,4473921,21826,349217,406323,345154,5522465,88359441,4473922,71582753,349218,348979,5583665,5522466,25651,410417,6566673,105066769,5587490,5583666,89338657,101,1617,7,113,1809,28945,463121,7409937,1618,25889,114]
private theorem check320 : ∀ i : Fin 32, cs (decode 9 (table320[i.val]!)) = 320 + i.val := by
  decide +kernel
private theorem block320 (n : ℕ) (lo : 320 ≤ n) (hi : n < 352) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-320, by omega⟩
  have eqn : 320+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check320 i).trans eqn⟩

private def table352 : Array ℕ := #[1825,29201,467217,7475473,119607569,25890,414241,1826,29217,467473,7479569,119673105,1914769681,414242,6627873,29218,1619,25905,115,1841,29457,471313,7541009,1365,21841,349457,1842,29473,471569,345156,5522497,21842]
private theorem check352 : ∀ i : Fin 32, cs (decode 9 (table352[i.val]!)) = 352 + i.val := by
  decide +kernel
private theorem block352 (n : ℕ) (lo : 352 ≤ n) (hi : n < 384) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-352, by omega⟩
  have eqn : 352+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check352 i).trans eqn⟩

private def table384 : Array ℕ := #[349473,5591569,29474,471585,7545361,5522498,88359969,349474,5591585,89465361,471586,25907,414513,1843,29489,471825,7549201,120787217,21843,349489,5591825,1620,25921,116,1857,29713,475409,7606545,121704721,25922,414753,1858]
private theorem check384 : ∀ i : Fin 32, cs (decode 9 (table384[i.val]!)) = 384 + i.val := by
  decide +kernel
private theorem block384 (n : ℕ) (lo : 384 ≤ n) (hi : n < 416) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-384, by omega⟩
  have eqn : 384+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check384 i).trans eqn⟩

private def table416 : Array ℕ := #[29729,475665,7610641,121770257,1948324113,414754,414515,29730,29491,471857,7549713,120795409,1932726545,349491,5591857,475682,102,1633,1859,29745,475921,7614737,121835793,21844,1634,26145,29746,475937,7614993,5522500,88360001,349506]
private theorem check416 : ∀ i : Fin 32, cs (decode 9 (table416[i.val]!)) = 416 + i.val := by
  decide +kernel
private theorem block416 (n : ℕ) (lo : 416 ≤ n) (hi : n < 448) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-416, by omega⟩
  have eqn : 416+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check416 i).trans eqn⟩

private def table448 : Array ℕ := #[26146,418337,475938,471859,7549745,120795921,1932734737,5592098,418338,6693409,7615010,1635,26161,29747,475953,7615249,6693410,107094561,1621,25937,117,1873,29969,1860,29761,476177,25938,415009,1874,29985,479761,29762]
private theorem check448 : ∀ i : Fin 32, cs (decode 9 (table448[i.val]!)) = 448 + i.val := by
  decide +kernel
private theorem block448 (n : ℕ) (lo : 448 ≤ n) (hi : n < 480) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-448, by omega⟩
  have eqn : 448+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check448 i).trans eqn⟩

private def table480 : Array ℕ := #[476193,7619089,415010,6640161,29986,479777,26163,418609,475955,7615281,6640162,106242593,479778,25939,415025,1875,1636,26177,29763,476209,21845,349521,5592337,30002,26178,418849,476210,7619361,349522,5592353,89477649,480034]
private theorem check480 : ∀ i : Fin 32, cs (decode 9 (table480[i.val]!)) = 480 + i.val := by
  decide +kernel
private theorem block480 (n : ℕ) (lo : 480 ≤ n) (hi : n < 512) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-480, by omega⟩
  have eqn : 480+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check480 i).trans eqn⟩

private def table512 : Array ℕ := #[8,129,2065,33041,528657,8458513,135336209,7680546,130,2081,33297,26179,418865,476211,7619377,349523,2082,33313,25940,415041,1876,30017,480273,29764,33314,533025,415042,131,2097,33553,536849,476226]
private theorem check512 : ∀ i : Fin 32, cs (decode 9 (table512[i.val]!)) = 512 + i.val := by
  decide +kernel
private theorem block512 (n : ℕ) (lo : 512 ≤ n) (hi : n < 544) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-512, by omega⟩
  have eqn : 512+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check512 i).trans eqn⟩

private def table544 : Array ℕ := #[533026,8528417,6640674,2098,33569,537105,418867,6701873,8528418,136454689,5592371,33570,537121,1637,26193,118,1889,30225,483601,537122,349524,26194,2099,1890,30241,483857,7741713,8593954,5592386,419106,33586,30242]
private theorem check544 : ∀ i : Fin 32, cs (decode 9 (table544[i.val]!)) = 544 + i.val := by
  decide +kernel
private theorem block544 (n : ℕ) (lo : 544 ≤ n) (hi : n < 576) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-544, by omega⟩
  have eqn : 544+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check544 i).trans eqn⟩

private def table576 : Array ℕ := #[132,2113,33809,540945,8655121,6705698,537378,483874,2114,33825,1891,30257,484113,7745809,8598050,25941,33826,1877,30033,480529,30020,480321,7685137,415058,541218,30034,480545,2115,33841,541457,8663313,6640930]
private theorem check576 : ∀ i : Fin 32, cs (decode 9 (table576[i.val]!)) = 576 + i.val := by
  decide +kernel
private theorem block576 (n : ℕ) (lo : 576 ≤ n) (hi : n < 608) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-576, by omega⟩
  have eqn : 576+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check576 i).trans eqn⟩

private def table608 : Array ℕ := #[8659490,480546,7688737,33842,541473,30259,484145,7746321,123941137,7688738,415059,541474,30035,26196,419137,1892,30273,484369,7749905,8663586,480562,419138,33843,30274,484385,7750161,124002577,138617378,7688994,133,2129,34065]
private theorem check608 : ∀ i : Fin 32, cs (decode 9 (table608[i.val]!)) = 608 + i.val := by
  decide +kernel
private theorem block608 (n : ℕ) (lo : 608 ≤ n) (hi : n < 640) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-608, by omega⟩
  have eqn : 608+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check608 i).trans eqn⟩

private def table640 : Array ℕ := #[2116,33857,541713,8667409,138678545,2130,34081,545297,1638,26209,30275,484401,7750417,34082,545313,415060,26210,30036,480577,7689233,480324,545314,8725025,6640962,2131,34097,545553,33859,541745,8667921,138686737,106255394]
private theorem check640 : ∀ i : Fin 32, cs (decode 9 (table640[i.val]!)) = 640 + i.val := by
  decide +kernel
private theorem block640 (n : ℕ) (lo : 640 ≤ n) (hi : n < 672) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-640, by omega⟩
  have eqn : 640+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check640 i).trans eqn⟩

private def table672 : Array ℕ := #[34098,545569,8729105,26211,419377,484403,7750449,124007185,545570,8729121,26197,419153,1893,30289,119,1905,30481,487697,419154,34099,30290,484641,1906,30497,487953,7807249,6706466,545586,484642,2132,34113,545809]
private theorem check672 : ∀ i : Fin 32, cs (decode 9 (table672[i.val]!)) = 672 + i.val := by
  decide +kernel
private theorem block672 (n : ℕ) (lo : 672 ≤ n) (hi : n < 704) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-672, by omega⟩
  have eqn : 672+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check672 i).trans eqn⟩

private def table704 : Array ℕ := #[33860,541761,8668177,8729378,7754274,34114,545825,30291,26212,1907,30513,488209,415061,545826,30037,480593,419394,30514,488225,7811601,6640978,8733218,480594,7689505,134,9,145,2321,37137,594193,9507089,152113425]
private theorem check704 : ∀ i : Fin 32, cs (decode 9 (table704[i.val]!)) = 704 + i.val := by
  decide +kernel
private theorem block704 (n : ℕ) (lo : 704 ≤ n) (hi : n < 736) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-704, by omega⟩
  have eqn : 704+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check704 i).trans eqn⟩

private def table736 : Array ℕ := #[2146,146,2337,37393,30515,488241,7811857,6640979,34338,2338,37409,598545,30292,484673,1908,30529,488465,37410,598561,2147,147,2353,37649,602385,9638161,598562,2133,34129,2354,37665,602641,488243]
private theorem check736 : ∀ i : Fin 32, cs (decode 9 (table736[i.val]!)) = 736 + i.val := by
  decide +kernel
private theorem block736 (n : ℕ) (lo : 736 ≤ n) (hi : n < 768) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-736, by omega⟩
  have eqn : 736+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check736 i).trans eqn⟩

private def table768 : Array ℕ := #[541764,8668225,34130,546081,37666,26213,419409,1894,30305,30531,488497,7815953,602658,419410,34355,2355,37681,602897,9646353,154341649,9642530,34131,546097,37682,2148,148,2369,37905,606481,546098,8737569,602914]
private theorem check768 : ∀ i : Fin 32, cs (decode 9 (table768[i.val]!)) = 768 + i.val := by
  decide +kernel
private theorem block768 (n : ℕ) (lo : 768 ≤ n) (hi : n < 800) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-768, by omega⟩
  have eqn : 768+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check768 i).trans eqn⟩

private def table800 : Array ℕ := #[34370,2370,37921,606737,488499,7815985,125055761,419157,549922,37922,37683,1909,30545,488721,30532,488513,546099,606754,602930,30546,2371,37937,606993,9711889,8737586,9708066,34132,546113,37938,607009,9712145,7815987]
private theorem check800 : ∀ i : Fin 32, cs (decode 9 (table800[i.val]!)) = 800 + i.val := by
  decide +kernel
private theorem block800 (n : ℕ) (lo : 800 ≤ n) (hi : n < 832) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-800, by omega⟩
  have eqn : 800+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check800 i).trans eqn⟩

private def table832 : Array ℕ := #[8668228,138691649,546114,8737825,607010,602931,30547,30308,484929,488515,7816241,480597,7689553,9646898,488754,37939,607025,9712401,155398417,7689554,123032865,2149,149,135,2161,2372,37953,607249,9715985,34386,2386,2162]
private theorem check832 : ∀ i : Fin 32, cs (decode 9 (table832[i.val]!)) = 832 + i.val := by
  decide +kernel
private theorem block832 (n : ℕ) (lo : 832 ≤ n) (hi : n < 864) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-832, by omega⟩
  have eqn : 832+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check832 i).trans eqn⟩

private def table864 : Array ℕ := #[34593,37954,607265,9716241,7816243,550178,38178,34594,553505,607266,607027,30548,488769,7820305,610850,553506,34387,2387,2163,34609,37955,607281,9716497,34133,546129,38194,34610,553761,607282,9716513,155464209,546130]
private theorem check864 : ∀ i : Fin 32, cs (decode 9 (table864[i.val]!)) = 864 + i.val := by
  decide +kernel
private theorem block864 (n : ℕ) (lo : 864 ≤ n) (hi : n < 896) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-864, by omega⟩
  have eqn : 864+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check864 i).trans eqn⟩

private def table896 : Array ℕ := #[8738081,611106,553762,8860193,30309,484945,1910,30561,488977,7823633,8860194,550195,38195,34611,30562,488993,7823889,125182225,546131,8738097,611122,34388,2388,2164,34625,37956,607297,9716753,9777954,550210,38210,34626]
private theorem check896 : ∀ i : Fin 32, cs (decode 9 (table896[i.val]!)) = 896 + i.val := by
  decide +kernel
private theorem block896 (n : ℕ) (lo : 896 ≤ n) (hi : n < 928) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-896, by omega⟩
  have eqn : 896+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check896 i).trans eqn⟩

private def table928 : Array ℕ := #[554017,30563,489009,7824145,6706517,8803362,611362,554018,30549,488785,7820561,488772,7820353,8738099,9781794,8864290,2150,150,2401,38417,614673,9834769,157356305,546132,34402,2402,38433,614929,489011,7824177,125186833,8738114]
private theorem check928 : ∀ i : Fin 32, cs (decode 9 (table928[i.val]!)) = 928 + i.val := by
  decide +kernel
private theorem block928 (n : ℕ) (lo : 928 ≤ n) (hi : n < 960) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-928, by omega⟩
  have eqn : 928+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check928 i).trans eqn⟩

private def table960 : Array ℕ := #[550434,38434,614945,488787,484948,7759169,30564,489025,7824401,614946,9839137,34403,2403,38449,615185,9842961,157487377,9839138,34389,2389,2165,34641,38212,34628,554049,607300,550226,38226,34642,554273,611394,30310]
private theorem check960 : ∀ i : Fin 32, cs (decode 9 (table960[i.val]!)) = 960 + i.val := by
  decide +kernel
private theorem block960 (n : ℕ) (lo : 960 ≤ n) (hi : n < 992) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-960, by omega⟩
  have eqn : 960+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check960 i).trans eqn⟩

private def table992 : Array ℕ := #[484961,489027,7824433,611618,554274,8868385,550451,38451,10,161,2577,41233,659729,550227,38227,34643,162,2593,41489,663825,546133,8738129,611634,554290,2594,41505,664081,10625297,8738130,139810081,9786146,8868642]
private theorem check992 : ∀ i : Fin 32, cs (decode 9 (table992[i.val]!)) = 992 + i.val := by
  decide +kernel
private theorem block992 (n : ℕ) (lo : 992 ≤ n) (hi : n < 1024) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-992, by omega⟩
  have eqn : 992+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check992 i).trans eqn⟩

private def table1024 : Array ℕ := #[136,2177,34833,163,2609,1911,30577,489233,2178,34849,557585,2610,41761,30578,489249,7827985,34850,557601,550228,41762,34644,554305,611396,554052,557602,8921633,8803650,2179,34865,557841,2611,41777]
private theorem check1024 : ∀ i : Fin 32, cs (decode 9 (table1024[i.val]!)) = 1024 + i.val := by
  decide +kernel
private theorem block1024 (n : ℕ) (lo : 1024 ≤ n) (hi : n < 1056) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1024, by omega⟩
  have eqn : 1024+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1024 i).trans eqn⟩

private def table1056 : Array ℕ := #[30579,489265,7828241,34866,557857,488789,41778,668449,164,2625,42001,672017,10752273,34405,2405,2166,151,2417,38673,618769,9900305,550482,38482,34658,2418,38689,619025,489267,7828273,8807714,615714,554530]
private theorem check1056 : ∀ i : Fin 32, cs (decode 9 (table1056[i.val]!)) = 1056 + i.val := by
  decide +kernel
private theorem block1056 (n : ℕ) (lo : 1056 ≤ n) (hi : n < 1088) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1056, by omega⟩
  have eqn : 1056+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1056 i).trans eqn⟩

private def table1088 : Array ℕ := #[2180,34881,558097,2627,42033,30580,489281,7828497,34882,38483,34659,2419,38705,619281,9908497,550229,38229,34645,554321,38706,619297,9908753,7828275,8803666,611666,554322,8869153,34883,558129,8930065,42035,672561]
private theorem check1088 : ∀ i : Fin 32, cs (decode 9 (table1088[i.val]!)) = 1088 + i.val := by
  decide +kernel
private theorem block1088 (n : ℕ) (lo : 1088 ≤ n) (hi : n < 1120) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1088, by omega⟩
  have eqn : 1088+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1088 i).trans eqn⟩

private def table1120 : Array ℕ := #[489283,7828529,125256465,558130,615731,165,2641,42257,2628,42049,672785,611667,554323,2642,42273,34660,2420,38721,619537,9912593,8869170,42274,676385,554562,38722,619553,9912849,7828531,125256497,2181,34897,558353]
private theorem check1120 : ∀ i : Fin 32, cs (decode 9 (table1120[i.val]!)) = 1120 + i.val := by
  decide +kernel
private theorem block1120 (n : ℕ) (lo : 1120 ≤ n) (hi : n < 1152) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1120, by omega⟩
  have eqn : 1120+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1120 i).trans eqn⟩

private def table1152 : Array ℕ := #[2643,42289,30581,42051,672817,34898,558369,8933905,42290,2406,38497,38723,619569,558370,8933921,8803668,676642,38498,615969,619570,9913121,8933922,142942753,140858690,34899,558385,8934161,42291,676657,489299,672819,10765105]
private theorem check1152 : ∀ i : Fin 32, cs (decode 9 (table1152[i.val]!)) = 1152 + i.val := by
  decide +kernel
private theorem block1152 (n : ℕ) (lo : 1152 ≤ n) (hi : n < 1184) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1152, by omega⟩
  have eqn : 1152+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1152 i).trans eqn⟩

private def table1184 : Array ℕ := #[558386,8934177,7820629,676658,38499,2644,42305,676881,42052,672833,550485,38485,34661,2421,2167,34673,38724,619585,9913361,615762,554578,38738,34674,554785,619586,9913377,158614033,9852194,8873250,34900,558401,615987]
private theorem check1184 : ∀ i : Fin 32, cs (decode 9 (table1184[i.val]!)) = 1184 + i.val := by
  decide +kernel
private theorem block1184 (n : ℕ) (lo : 1184 ≤ n) (hi : n < 1216) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1184, by omega⟩
  have eqn : 1184+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1184 i).trans eqn⟩

private def table1216 : Array ℕ := #[166,2657,42513,680209,10883345,558402,615763,554579,2658,42529,680465,619587,9913393,611669,554325,8869201,42530,680481,10887697,9913394,158614305,9786706,8869202,141907233,2182,152,2433,2659,42545,30582,489313,7829009]
private theorem check1216 : ∀ i : Fin 32, cs (decode 9 (table1216[i.val]!)) = 1216 + i.val := by
  decide +kernel
private theorem block1216 (n : ℕ) (lo : 1216 ≤ n) (hi : n < 1248) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1216, by omega⟩
  have eqn : 1216+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1216 i).trans eqn⟩

private def table1248 : Array ℕ := #[34914,2434,2645,42321,677137,42308,676929,10830865,558626,38946,42322,677153,554580,38740,34676,554817,619588,623138,677154,34915,2435,38961,42547,680753,489315,7829041,34901,558417,38962,42323,677169,489301]
private theorem check1248 : ∀ i : Fin 32, cs (decode 9 (table1248[i.val]!)) = 1248 + i.val := by
  decide +kernel
private theorem block1248 (n : ℕ) (lo : 1248 ≤ n) (hi : n < 1280) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1248, by omega⟩
  have eqn : 1248+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1248 i).trans eqn⟩

private def table1280 : Array ℕ := #[2660,42561,680977,10895633,623394,677170,38501,34662,2422,38753,620049,9920785,9974306,10834722,616018,38963,38754,620065,9921041,7829043,125264689,558419,8934705,623410,34916,2436,38977,42563,681009,489316,7829057,9974562]
private theorem check1280 : ∀ i : Fin 32, cs (decode 9 (table1280[i.val]!)) = 1280 + i.val := by
  decide +kernel
private theorem block1280 (n : ℕ) (lo : 1280 ≤ n) (hi : n < 1312) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1280, by omega⟩
  have eqn : 1280+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1280 i).trans eqn⟩

private def table1312 : Array ℕ := #[558658,38978,42324,38755,620081,676932,10830913,8807765,615765,623650,38741,34677,554833,619844,554820,8877121,9852242,9978402,619858,11,177,2833,45329,725265,11604241,185667857,558420,178,2849,2661,42577,167]
private theorem check1312 : ∀ i : Fin 32, cs (decode 9 (table1312[i.val]!)) = 1312 + i.val := by
  decide +kernel
private theorem block1312 (n : ℕ) (lo : 1312 ≤ n) (hi : n < 1344) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1312, by omega⟩
  have eqn : 1312+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1312 i).trans eqn⟩

private def table1344 : Array ℕ := #[2673,42769,684305,2850,45601,42578,681249,2674,42785,684561,10952977,45602,729633,681250,179,2865,45841,733457,11735313,729634,11674145,34917,2866,2183,34929,38980,2675,42801,30583,489329,45858,34930]
private theorem check1344 : ∀ i : Fin 32, cs (decode 9 (table1344[i.val]!)) = 1344 + i.val := by
  decide +kernel
private theorem block1344 (n : ℕ) (lo : 1344 ≤ n) (hi : n < 1376) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1344, by omega⟩
  have eqn : 1344+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1344 i).trans eqn⟩

private def table1376 : Array ℕ := #[558881,38502,42802,684833,489330,7829281,733730,558882,8942113,2867,45873,733969,11743505,9917508,11739682,8942114,558675,45874,34931,180,2881,46097,737553,489331,7829297,733986,558898,2882,46113,42580,681281,2676]
private theorem check1376 : ∀ i : Fin 32, cs (decode 9 (table1376[i.val]!)) = 1376 + i.val := by
  decide +kernel
private theorem block1376 (n : ℕ) (lo : 1376 ≤ n) (hi : n < 1408) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1376, by omega⟩
  have eqn : 1376+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1376 i).trans eqn⟩

private def table1408 : Array ℕ := #[42817,685073,10961169,46114,45875,38757,34678,2423,38769,620305,9924881,737826,734002,620114,2883,46129,738065,11809041,7829299,11805218,11744034,558676,46130,34932,2662,42593,42819,685105,489332,7829313,738082,558914]
private theorem check1408 : ∀ i : Fin 32, cs (decode 9 (table1408[i.val]!)) = 1408 + i.val := by
  decide +kernel
private theorem block1408 (n : ℕ) (lo : 1408 ≤ n) (hi : n < 1440) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1408, by omega⟩
  have eqn : 1408+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1408 i).trans eqn⟩

private def table1440 : Array ℕ := #[42594,681505,38771,620337,9925393,9852245,11809314,619861,681506,46131,738097,11809553,188952849,157635922,188949026,9917778,181,2897,153,2449,39185,626961,10031377,7829315,2898,46369,2450,39201,2677,42833,685329,42820]
private theorem check1440 : ∀ i : Fin 32, cs (decode 9 (table1440[i.val]!)) = 1440 + i.val := by
  decide +kernel
private theorem block1440 (n : ℕ) (lo : 1440 ≤ n) (hi : n < 1472) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1440, by omega⟩
  have eqn : 1440+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1440 i).trans eqn⟩

private def table1472 : Array ℕ := #[46370,741921,39202,627233,42834,685345,554852,38772,620353,9925649,627234,2899,46385,2451,39217,627473,10039569,160633105,558677,46386,34933,39218,627489,42835,42596,681537,685123,742178,558930,627490,616037,685362]
private theorem check1472 : ∀ i : Fin 32, cs (decode 9 (table1472[i.val]!)) = 1472 + i.val := by
  decide +kernel
private theorem block1472 (n : ℕ) (lo : 1472 ≤ n) (hi : n < 1504) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1472, by omega⟩
  have eqn : 1472+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1472 i).trans eqn⟩

private def table1504 : Array ℕ := #[38758,620129,620355,9925681,8942882,10039842,46387,742193,168,2689,43025,688401,11014417,8938835,742194,558931,2690,43041,2452,39233,627729,10043665,11875106,8942898,43042,688673,39234,627745,42836,685377,10966033,685124]
private theorem check1504 : ∀ i : Fin 32, cs (decode 9 (table1504[i.val]!)) = 1504 + i.val := by
  decide +kernel
private theorem block1504 (n : ℕ) (lo : 1504 ≤ n) (hi : n < 1536) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1504, by omega⟩
  have eqn : 1504+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1504 i).trans eqn⟩

private def table1536 : Array ℕ := #[2184,34945,559121,2691,43057,34679,554865,620356,34946,559137,8946193,182,2913,46609,745745,11931921,559138,8946209,8938836,2914,46625,42597,681553,2678,42849,685585,10969361,46626,746017,681554,43059,42850]
private theorem check1536 : ∀ i : Fin 32, cs (decode 9 (table1536[i.val]!)) = 1536 + i.val := by
  decide +kernel
private theorem block1536 (n : ℕ) (lo : 1536 ≤ n) (hi : n < 1568) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1536, by omega⟩
  have eqn : 1536+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1536 i).trans eqn⟩

private def table1568 : Array ℕ := #[685601,10969617,9925699,746018,11936289,10904866,2915,46641,2692,43073,689169,11026705,176427281,2901,46417,2453,2439,39025,42851,685617,489334,46418,742689,39250,39026,42837,685393,10966289,685380,742690,11883041,628002]
private theorem check1568 : ∀ i : Fin 32, cs (decode 9 (table1568[i.val]!)) = 1568 + i.val := by
  decide +kernel
private theorem block1568 (n : ℕ) (lo : 1568 ≤ n) (hi : n < 1600) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1568, by omega⟩
  have eqn : 1568+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1568 i).trans eqn⟩

private def table1600 : Array ℕ := #[34948,46643,746289,43075,689201,554868,8877889,10048034,46419,742705,39251,2916,46657,746513,11944209,7829347,742706,558933,628018,46658,746529,681556,10904897,42852,685633,10970129,10048290,746530,746291,620133,689203,38774]
private theorem check1600 : ∀ i : Fin 32, cs (decode 9 (table1600[i.val]!)) = 1600 + i.val := by
  decide +kernel
private theorem block1600 (n : ℕ) (lo : 1600 ≤ n) (hi : n < 1632) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1600, by omega⟩
  have eqn : 1600+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1600 i).trans eqn⟩

private def table1632 : Array ℕ := #[620385,9926161,158818577,742707,11883313,2693,43089,689425,43076,689217,11027473,11883314,8942931,43090,689441,39252,39028,624449,685635,10970161,7829348,689442,11031073,628034,624450,685396,620387,9926193,10966084,34949,559185,8946961]
private theorem check1632 : ∀ i : Fin 32, cs (decode 9 (table1632[i.val]!)) = 1632 + i.val := by
  decide +kernel
private theorem block1632 (n : ℕ) (lo : 1632 ≤ n) (hi : n < 1664) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1632, by omega⟩
  have eqn : 1632+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1632 i).trans eqn⟩

private def table1664 : Array ℕ := #[43091,689457,554869,689219,11027505,559186,8946977,143151633,2917,46673,183,2929,46865,749841,11997457,191959313,46674,746785,2930,46881,42853,685649,2679,42865,685841,10973457,46882,750113,685650,10970401,42866,685857]
private theorem check1664 : ∀ i : Fin 32, cs (decode 9 (table1664[i.val]!)) = 1664 + i.val := by
  decide +kernel
private theorem block1664 (n : ℕ) (lo : 1664 ≤ n) (hi : n < 1696) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1664, by omega⟩
  have eqn : 1664+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1664 i).trans eqn⟩

private def table1696 : Array ℕ := #[10973713,175579409,750114,46675,746801,2931,46897,750353,689220,11027521,46421,742737,39253,46898,34935,558961,624452,42867,685873,489335,628050,750370,558962,8943393,620134,685874,10973985,7829362,10048802,559188,746803,11948849]
private theorem check1696 : ∀ i : Fin 32, cs (decode 9 (table1696[i.val]!)) = 1696 + i.val := by
  decide +kernel
private theorem block1696 (n : ℕ) (lo : 1696 ≤ n) (hi : n < 1728) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1696, by omega⟩
  have eqn : 1696+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1696 i).trans eqn⟩

private def table1728 : Array ℕ := #[12,193,3089,49425,790801,742739,11883825,628051,194,3105,2932,46913,750609,12009745,7829363,10048818,3106,49697,46914,750625,685652,10970433,42868,685889,49698,2440,39041,195,3121,49937,38775,620401]
private theorem check1728 : ∀ i : Fin 32, cs (decode 9 (table1728[i.val]!)) = 1728 + i.val := by
  decide +kernel
private theorem block1728 (n : ℕ) (lo : 1728 ≤ n) (hi : n < 1760) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1728, by omega⟩
  have eqn : 1728+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1728 i).trans eqn⟩

private def table1760 : Array ℕ := #[795170,39042,43093,3122,49953,46915,750641,12010257,12722722,624674,689490,49954,799265,750642,558964,42854,685665,685891,10974257,799266,39043,624689,3123,49969,799505,620403,559189,8947025,624690,689491,49970,799521]
private theorem check1760 : ∀ i : Fin 32, cs (decode 9 (table1760[i.val]!)) = 1760 + i.val := by
  decide +kernel
private theorem block1760 (n : ℕ) (lo : 1760 ≤ n) (hi : n < 1792) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1760, by omega⟩
  have eqn : 1760+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1760 i).trans eqn⟩

private def table1792 : Array ℕ := #[196,3137,50193,803089,12849425,46677,746833,2933,3138,2455,39281,628497,10055953,746834,11949345,46930,50210,39282,628513,42869,685905,10974481,685892,750882,803362,39044,624705,3139,50225,803601,620404,9926465]
private theorem check1792 : ∀ i : Fin 32, cs (decode 9 (table1792[i.val]!)) = 1792 + i.val := by
  decide +kernel
private theorem block1792 (n : ℕ) (lo : 1792 ≤ n) (hi : n < 1824) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1792, by omega⟩
  have eqn : 1792+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1792 i).trans eqn⟩

private def table1824 : Array ℕ := #[746835,624706,46931,50226,39283,628529,10056465,742741,11883857,628053,750898,803618,628530,10056481,685907,685668,10970689,10048850,12014370,184,2945,47121,50227,803633,12858129,9926467,8947028,2946,47137,197,3153,2695]
private theorem check1824 : ∀ i : Fin 32, cs (decode 9 (table1824[i.val]!)) = 1824 + i.val := by
  decide +kernel
private theorem block1824 (n : ℕ) (lo : 1824 ≤ n) (hi : n < 1856) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1824, by omega⟩
  have eqn : 1824+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1824 i).trans eqn⟩

private def table1856 : Array ℕ := #[3140,50241,803857,47138,754209,3154,50465,43122,50242,39284,628545,754210,12067361,50466,2947,47153,754449,628546,10056737,685908,10974529,807458,47154,34951,3155,50481,43123,50243,803889,12862225,754466,559218]
private theorem check1856 : ∀ i : Fin 32, cs (decode 9 (table1856[i.val]!)) = 1856 + i.val := by
  decide +kernel
private theorem block1856 (n : ℕ) (lo : 1856 ≤ n) (hi : n < 1888) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1856, by omega⟩
  have eqn : 1856+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1856 i).trans eqn⟩

private def table1888 : Array ℕ := #[50482,807713,2934,46945,751121,12017937,12071458,8947490,807714,47155,46946,751137,685669,10970705,42870,685921,10974737,754482,751138,2948,47169,754705,685922,10974753,175596049,12071714,12018210,47170,754721,3156,50497,43124]
private theorem check1888 : ∀ i : Fin 32, cs (decode 9 (table1888[i.val]!)) = 1888 + i.val := by
  decide +kernel
private theorem block1888 (n : ℕ) (lo : 1888 ≤ n) (hi : n < 1920) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1888, by omega⟩
  have eqn : 1888+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1888 i).trans eqn⟩

private def table1920 : Array ℕ := #[50244,803905,746837,754722,46933,50498,39285,39031,624497,685923,10974769,12075554,750930,807970,47171,754737,685909,10974545,175592721,10974532,12014882,12927522,754738,559220,198,3169,50705,811281,12980497,11949395,12075810,750931]
private theorem check1920 : ∀ i : Fin 32, cs (decode 9 (table1920[i.val]!)) = 1920 + i.val := by
  decide +kernel
private theorem block1920 (n : ℕ) (lo : 1920 ≤ n) (hi : n < 1952) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1920, by omega⟩
  have eqn : 1920+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1920 i).trans eqn⟩

private def table1952 : Array ℕ := #[3170,50721,46948,751169,12018705,192299281,10048853,12014898,50722,811553,751170,12018721,10970708,175531329,685924,10974785,2949,47185,2456,3171,50737,811793,620406,9926497,47186,754977,3157,50513,43125,50500,808001,689988]
private theorem check1952 : ∀ i : Fin 32, cs (decode 9 (table1952[i.val]!)) = 1952 + i.val := by
  decide +kernel
private theorem block1952 (n : ℕ) (lo : 1952 ≤ n) (hi : n < 1984) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1952, by omega⟩
  have eqn : 1952+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1952 i).trans eqn⟩

private def table1984 : Array ℕ := #[754978,12079649,50514,808225,690002,808002,628564,624500,9992001,10974787,808226,47187,754993,39299,50739,811825,170,2721,43537,696593,559221,50515,808241,690003,2722,43553,696849,11149585,8947538,808242,12931873,46949]
private theorem check1984 : ∀ i : Fin 32, cs (decode 9 (table1984[i.val]!)) = 1984 + i.val := by
  decide +kernel
private theorem block1984 (n : ℕ) (lo : 1984 ≤ n) (hi : n < 2016) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-1984, by omega⟩
  have eqn : 1984+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check1984 i).trans eqn⟩

private def table2016 : Array ℕ := #[43554,2935,46961,751377,12022033,12931874,754995,751186,2696,43137,690193,2723,43569,42871,685937,10974993,43138,690209,39300,43570,697121,685938,10975009,175600145,690210,11043361,50516,808257,46963,751409,12022545,11039812]
private theorem check2016 : ∀ i : Fin 32, cs (decode 9 (table2016[i.val]!)) = 2016 + i.val := by
  decide +kernel
private theorem block2016 (n : ℕ) (lo : 2016 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 32 := ⟨n-2016, by omega⟩
  have eqn : 2016+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check2016 i).trans eqn⟩

private def table2048 : Array ℕ := #[34952]
private theorem check2048 : ∀ i : Fin 1, cs (decode 9 (table2048[i.val]!)) = 2048 + i.val := by
  decide +kernel
private theorem block2048 (n : ℕ) (lo : 2048 ≤ n) (hi : n < 2049) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  let i : Fin 1 := ⟨n-2048, by omega⟩
  have eqn : 2048+i.val = n := by dsimp [i]; omega
  exact ⟨_, decode_length 9 _, (check2048 i).trans eqn⟩
private theorem interval0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 64) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 32
  · exact block0 n lo h
  · exact block32 n (by omega) hi

private theorem interval1 (n : ℕ) (lo : 64 ≤ n) (hi : n < 128) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 96
  · exact block64 n lo h
  · exact block96 n (by omega) hi

private theorem interval2 (n : ℕ) (lo : 128 ≤ n) (hi : n < 192) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 160
  · exact block128 n lo h
  · exact block160 n (by omega) hi

private theorem interval3 (n : ℕ) (lo : 192 ≤ n) (hi : n < 256) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 224
  · exact block192 n lo h
  · exact block224 n (by omega) hi

private theorem interval4 (n : ℕ) (lo : 256 ≤ n) (hi : n < 320) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 288
  · exact block256 n lo h
  · exact block288 n (by omega) hi

private theorem interval5 (n : ℕ) (lo : 320 ≤ n) (hi : n < 384) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 352
  · exact block320 n lo h
  · exact block352 n (by omega) hi

private theorem interval6 (n : ℕ) (lo : 384 ≤ n) (hi : n < 448) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 416
  · exact block384 n lo h
  · exact block416 n (by omega) hi

private theorem interval7 (n : ℕ) (lo : 448 ≤ n) (hi : n < 512) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 480
  · exact block448 n lo h
  · exact block480 n (by omega) hi

private theorem interval8 (n : ℕ) (lo : 512 ≤ n) (hi : n < 576) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 544
  · exact block512 n lo h
  · exact block544 n (by omega) hi

private theorem interval9 (n : ℕ) (lo : 576 ≤ n) (hi : n < 640) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 608
  · exact block576 n lo h
  · exact block608 n (by omega) hi

private theorem interval10 (n : ℕ) (lo : 640 ≤ n) (hi : n < 704) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 672
  · exact block640 n lo h
  · exact block672 n (by omega) hi

private theorem interval11 (n : ℕ) (lo : 704 ≤ n) (hi : n < 768) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 736
  · exact block704 n lo h
  · exact block736 n (by omega) hi

private theorem interval12 (n : ℕ) (lo : 768 ≤ n) (hi : n < 832) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 800
  · exact block768 n lo h
  · exact block800 n (by omega) hi

private theorem interval13 (n : ℕ) (lo : 832 ≤ n) (hi : n < 896) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 864
  · exact block832 n lo h
  · exact block864 n (by omega) hi

private theorem interval14 (n : ℕ) (lo : 896 ≤ n) (hi : n < 960) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 928
  · exact block896 n lo h
  · exact block928 n (by omega) hi

private theorem interval15 (n : ℕ) (lo : 960 ≤ n) (hi : n < 1024) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 992
  · exact block960 n lo h
  · exact block992 n (by omega) hi

private theorem interval16 (n : ℕ) (lo : 1024 ≤ n) (hi : n < 1088) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1056
  · exact block1024 n lo h
  · exact block1056 n (by omega) hi

private theorem interval17 (n : ℕ) (lo : 1088 ≤ n) (hi : n < 1152) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1120
  · exact block1088 n lo h
  · exact block1120 n (by omega) hi

private theorem interval18 (n : ℕ) (lo : 1152 ≤ n) (hi : n < 1216) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1184
  · exact block1152 n lo h
  · exact block1184 n (by omega) hi

private theorem interval19 (n : ℕ) (lo : 1216 ≤ n) (hi : n < 1280) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1248
  · exact block1216 n lo h
  · exact block1248 n (by omega) hi

private theorem interval20 (n : ℕ) (lo : 1280 ≤ n) (hi : n < 1344) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1312
  · exact block1280 n lo h
  · exact block1312 n (by omega) hi

private theorem interval21 (n : ℕ) (lo : 1344 ≤ n) (hi : n < 1408) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1376
  · exact block1344 n lo h
  · exact block1376 n (by omega) hi

private theorem interval22 (n : ℕ) (lo : 1408 ≤ n) (hi : n < 1472) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1440
  · exact block1408 n lo h
  · exact block1440 n (by omega) hi

private theorem interval23 (n : ℕ) (lo : 1472 ≤ n) (hi : n < 1536) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1504
  · exact block1472 n lo h
  · exact block1504 n (by omega) hi

private theorem interval24 (n : ℕ) (lo : 1536 ≤ n) (hi : n < 1600) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1568
  · exact block1536 n lo h
  · exact block1568 n (by omega) hi

private theorem interval25 (n : ℕ) (lo : 1600 ≤ n) (hi : n < 1664) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1632
  · exact block1600 n lo h
  · exact block1632 n (by omega) hi

private theorem interval26 (n : ℕ) (lo : 1664 ≤ n) (hi : n < 1728) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1696
  · exact block1664 n lo h
  · exact block1696 n (by omega) hi

private theorem interval27 (n : ℕ) (lo : 1728 ≤ n) (hi : n < 1792) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1760
  · exact block1728 n lo h
  · exact block1760 n (by omega) hi

private theorem interval28 (n : ℕ) (lo : 1792 ≤ n) (hi : n < 1856) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1824
  · exact block1792 n lo h
  · exact block1824 n (by omega) hi

private theorem interval29 (n : ℕ) (lo : 1856 ≤ n) (hi : n < 1920) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1888
  · exact block1856 n lo h
  · exact block1888 n (by omega) hi

private theorem interval30 (n : ℕ) (lo : 1920 ≤ n) (hi : n < 1984) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1952
  · exact block1920 n lo h
  · exact block1952 n (by omega) hi

private theorem interval31 (n : ℕ) (lo : 1984 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 2016
  · exact block1984 n lo h
  · exact block2016 n (by omega) hi

private theorem interval32 (n : ℕ) (lo : 0 ≤ n) (hi : n < 128) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 64
  · exact interval0 n lo h
  · exact interval1 n (by omega) hi

private theorem interval33 (n : ℕ) (lo : 128 ≤ n) (hi : n < 256) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 192
  · exact interval2 n lo h
  · exact interval3 n (by omega) hi

private theorem interval34 (n : ℕ) (lo : 256 ≤ n) (hi : n < 384) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 320
  · exact interval4 n lo h
  · exact interval5 n (by omega) hi

private theorem interval35 (n : ℕ) (lo : 384 ≤ n) (hi : n < 512) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 448
  · exact interval6 n lo h
  · exact interval7 n (by omega) hi

private theorem interval36 (n : ℕ) (lo : 512 ≤ n) (hi : n < 640) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 576
  · exact interval8 n lo h
  · exact interval9 n (by omega) hi

private theorem interval37 (n : ℕ) (lo : 640 ≤ n) (hi : n < 768) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 704
  · exact interval10 n lo h
  · exact interval11 n (by omega) hi

private theorem interval38 (n : ℕ) (lo : 768 ≤ n) (hi : n < 896) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 832
  · exact interval12 n lo h
  · exact interval13 n (by omega) hi

private theorem interval39 (n : ℕ) (lo : 896 ≤ n) (hi : n < 1024) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 960
  · exact interval14 n lo h
  · exact interval15 n (by omega) hi

private theorem interval40 (n : ℕ) (lo : 1024 ≤ n) (hi : n < 1152) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1088
  · exact interval16 n lo h
  · exact interval17 n (by omega) hi

private theorem interval41 (n : ℕ) (lo : 1152 ≤ n) (hi : n < 1280) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1216
  · exact interval18 n lo h
  · exact interval19 n (by omega) hi

private theorem interval42 (n : ℕ) (lo : 1280 ≤ n) (hi : n < 1408) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1344
  · exact interval20 n lo h
  · exact interval21 n (by omega) hi

private theorem interval43 (n : ℕ) (lo : 1408 ≤ n) (hi : n < 1536) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1472
  · exact interval22 n lo h
  · exact interval23 n (by omega) hi

private theorem interval44 (n : ℕ) (lo : 1536 ≤ n) (hi : n < 1664) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1600
  · exact interval24 n lo h
  · exact interval25 n (by omega) hi

private theorem interval45 (n : ℕ) (lo : 1664 ≤ n) (hi : n < 1792) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1728
  · exact interval26 n lo h
  · exact interval27 n (by omega) hi

private theorem interval46 (n : ℕ) (lo : 1792 ≤ n) (hi : n < 1920) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1856
  · exact interval28 n lo h
  · exact interval29 n (by omega) hi

private theorem interval47 (n : ℕ) (lo : 1920 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1984
  · exact interval30 n lo h
  · exact interval31 n (by omega) hi

private theorem interval48 (n : ℕ) (lo : 0 ≤ n) (hi : n < 256) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 128
  · exact interval32 n lo h
  · exact interval33 n (by omega) hi

private theorem interval49 (n : ℕ) (lo : 256 ≤ n) (hi : n < 512) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 384
  · exact interval34 n lo h
  · exact interval35 n (by omega) hi

private theorem interval50 (n : ℕ) (lo : 512 ≤ n) (hi : n < 768) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 640
  · exact interval36 n lo h
  · exact interval37 n (by omega) hi

private theorem interval51 (n : ℕ) (lo : 768 ≤ n) (hi : n < 1024) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 896
  · exact interval38 n lo h
  · exact interval39 n (by omega) hi

private theorem interval52 (n : ℕ) (lo : 1024 ≤ n) (hi : n < 1280) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1152
  · exact interval40 n lo h
  · exact interval41 n (by omega) hi

private theorem interval53 (n : ℕ) (lo : 1280 ≤ n) (hi : n < 1536) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1408
  · exact interval42 n lo h
  · exact interval43 n (by omega) hi

private theorem interval54 (n : ℕ) (lo : 1536 ≤ n) (hi : n < 1792) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1664
  · exact interval44 n lo h
  · exact interval45 n (by omega) hi

private theorem interval55 (n : ℕ) (lo : 1792 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1920
  · exact interval46 n lo h
  · exact interval47 n (by omega) hi

private theorem interval56 (n : ℕ) (lo : 0 ≤ n) (hi : n < 512) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 256
  · exact interval48 n lo h
  · exact interval49 n (by omega) hi

private theorem interval57 (n : ℕ) (lo : 512 ≤ n) (hi : n < 1024) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 768
  · exact interval50 n lo h
  · exact interval51 n (by omega) hi

private theorem interval58 (n : ℕ) (lo : 1024 ≤ n) (hi : n < 1536) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1280
  · exact interval52 n lo h
  · exact interval53 n (by omega) hi

private theorem interval59 (n : ℕ) (lo : 1536 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1792
  · exact interval54 n lo h
  · exact interval55 n (by omega) hi

private theorem interval60 (n : ℕ) (lo : 0 ≤ n) (hi : n < 1024) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 512
  · exact interval56 n lo h
  · exact interval57 n (by omega) hi

private theorem interval61 (n : ℕ) (lo : 1024 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1536
  · exact interval58 n lo h
  · exact interval59 n (by omega) hi

private theorem interval62 (n : ℕ) (lo : 0 ≤ n) (hi : n < 2048) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 1024
  · exact interval60 n lo h
  · exact interval61 n (by omega) hi

private theorem interval63 (n : ℕ) (lo : 0 ≤ n) (hi : n < 2049) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n := by
  by_cases h : n < 2048
  · exact interval62 n lo h
  · exact block2048 n (by omega) hi
private theorem cubes_small (n : ℕ) (hn : n < 2049) :
    ∃ l : List ℕ, l.length = 9 ∧ cs l = n :=
  interval63 n (Nat.zero_le n) hn

private theorem scale_range (n : ℕ) (hn : 256 ≤ n) :
    ∃ t : ℕ, 256*(2^t)^3 ≤ n ∧ n < 2048*(2^t)^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 2048
    · exact ⟨0, by simpa using hn, by simpa using hs⟩
    · obtain ⟨t, hl, hu⟩ := ih (n/8) (by omega) (by omega)
      have hp : ((2:ℕ)^(t+1))^3 = 8*(2^t)^3 := by
        rw [pow_succ (2:ℕ) t, mul_pow]
        ring
      refine ⟨t+1, ?_, ?_⟩ <;> rw [hp] <;> omega

/- Lift an odd cube root, retaining a signed quotient throughout the lift. -/
private theorem lift_root (n : ℤ) (hn : n%2 = 1) (t : ℕ) :
    ∃ z : ℤ, 0 ≤ z ∧ z < 6*(2:ℤ)^t ∧
      (∃ u : ℤ, z=2*u+1) ∧ ∃ q : ℤ, n=z^3+6*(2:ℤ)^t*q := by
  induction t with
  | zero =>
    have H : n%6=1 ∨ n%6=3 ∨ n%6=5 := by omega
    rcases H with h | h | h
    · exact ⟨1, by decide, by decide, ⟨0, by decide⟩,
             n/6, by norm_num; omega⟩
    · exact ⟨3, by decide, by decide, ⟨1, by decide⟩,
             n/6-4, by norm_num; omega⟩
    · exact ⟨5, by decide, by decide, ⟨2, by decide⟩,
             n/6-20, by norm_num; omega⟩
  | succ t ih =>
    obtain ⟨z, hz, hzb, ⟨u, hu⟩, q, hq⟩ := ih
    let x : ℤ := 2^t
    change z < 6*x at hzb
    change n = z^3+6*x*q at hq
    rw [pow_succ (2:ℤ) t]
    change ∃ z' : ℤ, 0 ≤ z' ∧ z' < 6*(x*2) ∧
        (∃ u' : ℤ, z'=2*u'+1) ∧ ∃ q' : ℤ, n=z'^3+6*(x*2)*q'
    by_cases he : q%2=0
    · obtain ⟨r, hr⟩ : ∃ r : ℤ, q=2*r := ⟨q/2, by omega⟩
      exact ⟨z,hz,by omega,⟨u,hu⟩,r,by rw [hq,hr]; ring⟩
    · obtain ⟨r, hr⟩ : ∃ r : ℤ, q=2*r+1 := ⟨q/2, by omega⟩
      refine ⟨z+6*x, by omega, by omega, ⟨u+3*x, by omega⟩,
        r-(6*u^2+6*u+1+9*z*x+18*x^2), ?_⟩
      rw [hq,hr,hu]
      ring

private theorem root_nat (n t : ℕ) (hn : n%2=1) (hlo : 256*(2^t)^3≤n) :
    ∃ z r : ℕ, z<6*2^t ∧ n=z^3+6*2^t*r := by
  have ho : (n:ℤ)%2=1 := by exact_mod_cast hn
  obtain ⟨z,hz,hzb,_,q,he⟩ := lift_root (n:ℤ) ho t
  have hzb3 : z^3 ≤ (6*(2:ℤ)^t)^3 := by gcongr <;> omega
  have hloi : 256*((2:ℤ)^t)^3 ≤ (n:ℤ) := by exact_mod_cast hlo
  have hx : 0 < (2:ℤ)^t := by positivity
  have hq : 0≤q := by
    by_contra! hneg
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0≤6*(2:ℤ)^t by positivity) hneg.le
    have hx3 : 0<((2:ℤ)^t)^3 := by positivity
    nlinarith only [he,hzb3,hloi,hprod,hx3]
  refine ⟨z.toNat,q.toNat,?_,?_⟩
  · exact_mod_cast (show (z.toNat:ℤ)<6*2^t by simpa [Int.toNat_of_nonneg hz] using hzb)
  · exact_mod_cast (show (n:ℤ)=(z.toNat:ℤ)^3+6*2^t*(q.toNat:ℤ) by
        simpa [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg hq] using he)

private theorem pair_id (x u : ℕ) (hu : u≤x) :
    (x+u)^3+(x-u)^3 = 2*x^3+6*x*u^2 := by
  have h : x-u+u=x := by omega
  calc
    (x+u)^3+(x-u)^3 = ((x-u+u)+u)^3+(x-u)^3 := by rw [h]
    _ = 2*(x-u+u)^3+6*(x-u+u)*u^2 := by ring
    _ = _ := by rw [h]

private theorem scale_cs (x : ℕ) (l : List ℕ) : cs (l.map (x*·)) = x^3*cs l := by
  induction l with
  | nil => simp [cs]
  | cons u l ih =>
    change (x*u)^3+cs (l.map (x*·)) = x^3*(u^3+cs l)
    rw [ih,mul_pow,Nat.mul_add]

private theorem small_root {a x h : ℕ} (h1 : a^2≤h) (h2 : h<x^2) : a≤x := by
  by_contra! ht
  have H := Nat.pow_lt_pow_left ht (by decide : 2≠0)
  omega

private theorem odd_cover (n : ℕ) (hn : 256≤n) (ho : n%2=1) :
    ∃ l : List ℕ, l.length=18 ∧ cs l=n := by
  obtain ⟨t,hlo,hhi⟩ := scale_range n hn
  let x : ℕ := 2^t
  obtain ⟨z,r,hz,hnr⟩ := root_nat n t ho hlo
  change z < 6*x at hz
  change n = z^3+6*x*r at hnr
  change 256*x^3 ≤ n at hlo
  change n < 2048*x^3 at hhi
  have hx : 0<x := by dsimp [x]; positivity
  let h := r%(x^2)
  let u := r/(x^2)
  have hh : h<x^2 := Nat.mod_lt _ (by positivity)
  have hru : h+x^2*u=r := Nat.mod_add_div r (x^2)
  have hd : n = z^3 + (6*u)*x^3 + 6*x*h := by rw [hnr,←hru]; ring
  have hz3 : z^3 ≤ (6*x)^3 := Nat.pow_le_pow_left hz.le _
  have hhx : (6*x)*h < (6*x)*(x^2) := Nat.mul_lt_mul_of_pos_left hh (by positivity)
  have hx3 : 0<x^3 := by positivity
  have hlow : 8≤6*u := by
    by_contra! hlt
    have H := Nat.mul_le_mul_right (x^3) (show 6*u≤7 by omega)
    nlinarith only [H,hd,hlo,hz3,hhx,hx3]
  have hupper : 6*u<2048 := by
    by_contra! hge
    have H := Nat.mul_le_mul_right (x^3) hge
    nlinarith only [H,hd,hhi, Nat.zero_le (z^3), Nat.zero_le (6*x*h)]
  obtain ⟨L, hlen, hsum⟩ := cubes_small (6*u-8) (by omega)
  obtain ⟨a,b,c,d,habcd⟩ := Nat.sum_four_squares h
  have ha := small_root (a:=a) (by omega : a^2≤h) hh
  have hb := small_root (a:=b) (by omega : b^2≤h) hh
  have hc := small_root (a:=c) (by omega : c^2≤h) hh
  have hdd := small_root (a:=d) (by omega : d^2≤h) hh
  let W := [x+a,x-a,x+b,x-b,x+c,x-c,x+d,x-d]
  have hW : cs W=8*x^3+6*x*h := by
    have hgreen : cs W =
        ((x+a)^3+(x-a)^3)+((x+b)^3+(x-b)^3)+((x+c)^3+(x-c)^3)+((x+d)^3+(x-d)^3) := by
      dsimp [W,cs]
      ring
    rw [hgreen, pair_id x a ha, pair_id x b hb, pair_id x c hc, pair_id x d hdd, ←habcd]
    ring
  refine ⟨z::(W++L.map (x*·)), ?_, ?_⟩
  · simp [W,hlen]
  · have hadd (A B : List ℕ) : cs (A++B)=cs A+cs B := by simp [cs]
    change z^3+cs (W++L.map (x*·))=n
    rw [hadd,scale_cs,hW,hsum,hd]
    have hh8 : 6*u-8+8=6*u := by omega
    calc
      _ = z^3+((6*u-8)+8)*x^3+6*x*h := by ring
      _ = _ := by rw [hh8]

private theorem cover19 (n : ℕ) : ∃ l : List ℕ, l.length=19 ∧ cs l=n := by
  by_cases hn : n<257
  · obtain ⟨l,hl,h⟩ := cubes_small n (by omega)
    exact ⟨List.replicate 10 0 ++ l, by simp [hl], by simpa [cs] using h⟩
  · by_cases ho : n%2=1
    · obtain ⟨l,hl,h⟩ := odd_cover n (by omega) ho
      exact ⟨0::l,by simp [hl],by simpa [cs] using h⟩
    · obtain ⟨l,hl,h⟩ := odd_cover (n-1) (by omega) (by omega)
      refine ⟨1::l, by simp [hl], ?_⟩
      change 1^3+cs l=n
      rw [h]
      omega

end TaxicabCubeInternal

theorem taxicabNineteenCubeCover (n : ℕ) :
    ∃ l : Multiset ℕ, l.card = 19 ∧ (l.map (fun v => v^3)).sum = n := by
  obtain ⟨L,hlen,hsum⟩ := TaxicabCubeInternal.cover19 n
  exact ⟨(L : Multiset ℕ), by simpa using hlen, by simpa [TaxicabCubeInternal.cs] using hsum⟩

namespace Taxicab

theorem cubeCover (n : ℕ) : ∃ l : List ℕ,
    l.length ≤ 19 ∧ (l.map (fun a => a ^ 3)).sum = n := by
  obtain ⟨l, hl, hs⟩ := TaxicabCubeInternal.cover19 n
  exact ⟨l, hl.le, hs⟩

end Taxicab
