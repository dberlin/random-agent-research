module

public import ChartHighTree

@[expose] public section
namespace SphericalCovering.ChartEarly.Concentration.ExitMesh
open ChartHighTree

-- Proposed by certificates/chart_early_mesh.py. All intervals use units of 1/10^12.
structure Data where
  frame : Frame
  start : ℤ
  plan : Plan start 3584

-- The kappa column has a sharper far-tail proof using the reference kappa.
def Data.pass (d : Data) (n : ℕ) :=
  evaluate n d.frame .kappa (FixedBox.point 1080000000) d.plan &&
  verify n d.frame .line (FixedBox.point 135000000000) (FixedBox.point 306000000000)
    (FixedBox.point 75000000000) 9500000000000 d.plan &&
  verify n d.frame .transverse (FixedBox.point 162000000000) (FixedBox.point 306000000000)
    (FixedBox.point 90000000000) 9500000000000 d.plan &&
  verify n d.frame .correction (FixedBox.point 22000000000) (FixedBox.point 306000000000)
    (FixedBox.point 13000000000) 9500000000000 d.plan

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def data41 : Data :=
  ⟨⟨⟨362163401178,362163601179,true⟩,
    ⟨60323053237,60323253238,true⟩,⟨170920847051523,170922847051524,true⟩,
    ⟨53663401178,53663601179,true⟩,
    ⟨⟨361125844037,361126044038,true⟩,⟨59137963975,59138163976,true⟩,
     ⟨2972590600,2972600601,true⟩,⟨2605983242,2605993243,true⟩⟩,
    ⟨872750000000,875000000000,true⟩,1263,1264⟩,
    -2898,
    .split (-2808) (.direct .tangent) <|
    .split (-2717) (.direct .tangent) <|
    .split (-2536) (.direct .tangent) <|
    .split (-2355) (.direct .tangent) <|
    .split (-2174) (.direct .tangent) <|
    .split (-1812) (.direct .tangent) <|
    .split (-1449) (.direct .tangent) <|
    .split (-1087) (.direct .tangent) <|
    .split (-725) (.direct .tangent) <|
    .split (-363) (.direct .tangent) <|
    .split (-182) (.direct .tangent) <|
    .split 0 (.direct .tangent) <|
    .split 156 (.direct .tangent) <|
    .split 313 (.direct .tangent) <|
    .split 469 (.direct .tangent) <|
    .split 626 (.direct .tangent) <|
    .split 782 (.direct .tangent) <|
    .split 860 (.direct .tangent) <|
    .split 939 (.direct .quadratic) <|
    .split 1017 (.direct .quadratic) <|
    .split 1096 (.direct .quadratic) <|
    .split 1135 (.direct .quadratic) <|
    .split 1174 (.direct .quadratic) <|
    .split 1213 (.direct .quadratic) <|
    .split 1233 (.direct .quadratic) <|
    .split 1243 (.direct .quadratic) <|
    .split 1248 (.direct .quadratic) <|
    .split 1253 (.direct .quadratic) <|
    .split 1274 (.deriv 1253 20) <|
    .split 1276 (.direct (.right 40608627441)) <|
    .split 1278 (.direct (.right 48435415986)) <|
    .split 1280 (.direct (.right 56263825239)) <|
    .split 1283 (.direct (.right 64093851975)) <|
    .split 1287 (.direct (.right 75841917837)) <|
    .split 1292 (.direct (.right 91511636930)) <|
    .split 1296 (.direct (.right 111107800212)) <|
    .split 1301 (.direct (.right 126791911369)) <|
    .split 1310 (.direct (.right 146405984575)) <|
    .split 1319 (.direct (.right 181736183841)) <|
    .split 1328 (.direct (.right 217098113777)) <|
    .split 1346 (.direct (.right 252491493000)) <|
    .split 1364 (.direct (.right 323371487641)) <|
    .split 1382 (.direct (.right 394373972217)) <|
    .split 1400 (.direct (.right 465496794710)) <|
    .split 1418 (.direct (.right 536737845777)) <|
    .split 1454 (.direct (.right 608095057981)) <|
    .split 1490 (.direct (.right 751149900171)) <|
    .split 1526 (.direct (.right 894645587114)) <|
    .split 1562 (.direct (.right 1038567002045)) <|
    .split 1634 (.direct (.right 1182899620819)) <|
    .split 1706 (.direct (.right 1472743192855)) <|
    .split 1778 (.direct (.right 1764071070122)) <|
    .split 1851 (.direct (.right 2056786051560)) <|
    .split 1995 (.direct (.right 2354890556784)) <|
    .split 2140 (.direct (.right 2946512636098)) <|
    .split 2284 (.direct (.right 3546553442278)) <|
    .split 2429 (.direct (.right 4146226312790)) <|
    .split 2573 (.direct (.right 4753417500748)) <|
    .split 2717 (.direct (.right 5359374097558)) <|
    .split 3006 (.direct (.right 5967947874541)) <|
    .split 3295 (.direct (.right 7196120805857)) <|
    .split 3439 (.direct (.right 8431874358974)) <|
    .direct (.right 9049985953188)⟩

theorem pass41 : data41.pass 41 = true := by decide +kernel

def data42 : Data :=
  ⟨⟨⟨357684226851,357684426852,true⟩,
    ⟨59597566642,59597766643,true⟩,⟨174548001885225,174550001885226,true⟩,
    ⟨53184226851,53184426852,true⟩,
    ⟨⟨356680289796,356680489797,true⟩,⟨58454914304,58455114305,true⟩,
     ⟨2901076366,2901086367,true⟩,⟨2552199840,2552209841,true⟩⟩,
    ⟨875853658536,878048780488,true⟩,1247,1248⟩,
    -2926,
    .split (-2835) (.direct .tangent) <|
    .split (-2744) (.direct .tangent) <|
    .split (-2561) (.direct .tangent) <|
    .split (-2378) (.direct .tangent) <|
    .split (-2195) (.direct .tangent) <|
    .split (-1829) (.direct .tangent) <|
    .split (-1463) (.direct .tangent) <|
    .split (-1098) (.direct .tangent) <|
    .split (-732) (.direct .tangent) <|
    .split (-366) (.direct .tangent) <|
    .split 0 (.direct .tangent) <|
    .split 154 (.direct .tangent) <|
    .split 309 (.direct .tangent) <|
    .split 463 (.direct .tangent) <|
    .split 618 (.direct .tangent) <|
    .split 772 (.direct .tangent) <|
    .split 849 (.direct .tangent) <|
    .split 927 (.direct .quadratic) <|
    .split 1004 (.direct .quadratic) <|
    .split 1082 (.direct .quadratic) <|
    .split 1120 (.direct .quadratic) <|
    .split 1159 (.direct .quadratic) <|
    .split 1198 (.direct .quadratic) <|
    .split 1217 (.direct .quadratic) <|
    .split 1227 (.direct .quadratic) <|
    .split 1232 (.direct .quadratic) <|
    .split 1237 (.direct .quadratic) <|
    .split 1258 (.deriv 1237 20) <|
    .split 1260 (.direct (.right 42515303714)) <|
    .split 1262 (.direct (.right 50417577666)) <|
    .split 1264 (.direct (.right 58321509849)) <|
    .split 1267 (.direct (.right 66227096970)) <|
    .split 1271 (.direct (.right 78088573296)) <|
    .split 1276 (.direct (.right 93909636261)) <|
    .split 1280 (.direct (.right 113695186812)) <|
    .split 1285 (.direct (.right 129530972640)) <|
    .split 1294 (.direct (.right 149334843648)) <|
    .split 1303 (.direct (.right 185007246272)) <|
    .split 1312 (.direct (.right 220712100125)) <|
    .split 1330 (.direct (.right 256449113617)) <|
    .split 1348 (.direct (.right 328018467925)) <|
    .split 1366 (.direct (.right 399713034957)) <|
    .split 1403 (.direct (.right 471530586147)) <|
    .split 1439 (.direct (.right 619532554015)) <|
    .split 1475 (.direct (.right 764006931531)) <|
    .split 1511 (.direct (.right 908930888171)) <|
    .split 1548 (.direct (.right 1054288813537)) <|
    .split 1620 (.direct (.right 1204120915934)) <|
    .split 1693 (.direct (.right 1496896341818)) <|
    .split 1766 (.direct (.right 1795278169005)) <|
    .split 1839 (.direct (.right 2095107047529)) <|
    .split 1984 (.direct (.right 2396286939071)) <|
    .split 2130 (.direct (.right 2998185320642)) <|
    .split 2275 (.direct (.right 3608648223220)) <|
    .split 2421 (.direct (.right 4218782067593)) <|
    .split 2566 (.direct (.right 4836543178161)) <|
    .split 2711 (.direct (.right 5453077890686)) <|
    .split 3002 (.direct (.right 6072270930401)) <|
    .split 3293 (.direct (.right 7321817657753)) <|
    .split 3438 (.direct (.right 8579027033536)) <|
    .direct (.right 9207864359753)⟩

theorem pass42 : data42.pass 42 = true := by decide +kernel

def data43 : Data :=
  ⟨⟨⟨353236985934,353237185935,true⟩,
    ⟨58915180807,58915380808,true⟩,⟨178062792165629,178064792165630,true⟩,
    ⟨52736985934,52737185935,true⟩,
    ⟨⟨352264633104,352264833105,true⟩,⟨57812290286,57812490287,true⟩,
     ⟨2834328677,2834338678,true⟩,⟨2502033283,2502043284,true⟩⟩,
    ⟨878809523809,880952380953,true⟩,1230,1231⟩,
    -2953,
    .split (-2861) (.direct .tangent) <|
    .split (-2769) (.direct .tangent) <|
    .split (-2584) (.direct .tangent) <|
    .split (-2400) (.direct .tangent) <|
    .split (-2215) (.direct .tangent) <|
    .split (-1846) (.direct .tangent) <|
    .split (-1477) (.direct .tangent) <|
    .split (-1108) (.direct .tangent) <|
    .split (-739) (.direct .tangent) <|
    .split (-370) (.direct .tangent) <|
    .split 0 (.direct .tangent) <|
    .split 152 (.direct .tangent) <|
    .split 305 (.direct .tangent) <|
    .split 457 (.direct .tangent) <|
    .split 610 (.direct .tangent) <|
    .split 762 (.direct .tangent) <|
    .split 838 (.direct .tangent) <|
    .split 915 (.direct .quadratic) <|
    .split 991 (.direct .quadratic) <|
    .split 1067 (.direct .quadratic) <|
    .split 1105 (.direct .quadratic) <|
    .split 1143 (.direct .quadratic) <|
    .split 1181 (.direct .quadratic) <|
    .split 1200 (.direct .quadratic) <|
    .split 1210 (.direct .quadratic) <|
    .split 1215 (.direct .quadratic) <|
    .split 1220 (.direct .quadratic) <|
    .split 1241 (.deriv 1220 20) <|
    .split 1243 (.direct (.right 40441275613)) <|
    .split 1245 (.direct (.right 48413990416)) <|
    .split 1247 (.direct (.right 56388403092)) <|
    .split 1250 (.direct (.right 64364510189)) <|
    .split 1254 (.direct (.right 76331840334)) <|
    .split 1259 (.direct (.right 92294178845)) <|
    .split 1268 (.direct (.right 112256542826)) <|
    .split 1277 (.direct (.right 148215071318)) <|
    .split 1286 (.direct (.right 184207117259)) <|
    .split 1295 (.direct (.right 220232375212)) <|
    .split 1314 (.direct (.right 256290542884)) <|
    .split 1332 (.direct (.right 332520072460)) <|
    .split 1350 (.direct (.right 404869078922)) <|
    .split 1387 (.direct (.right 477343737197)) <|
    .split 1423 (.direct (.right 626704483231)) <|
    .split 1460 (.direct (.right 772510828084)) <|
    .split 1496 (.direct (.right 922845287468)) <|
    .split 1533 (.direct (.right 1069565178809)) <|
    .split 1606 (.direct (.right 1220805194797)) <|
    .split 1679 (.direct (.right 1520457871193)) <|
    .split 1752 (.direct (.right 1821687033469)) <|
    .split 1826 (.direct (.right 2124385610858)) <|
    .split 1972 (.direct (.right 2432629390381)) <|
    .split 2119 (.direct (.right 3044556679841)) <|
    .split 2265 (.direct (.right 3665196634263)) <|
    .split 2412 (.direct (.right 4285552214637)) <|
    .split 2558 (.direct (.right 4913644552078)) <|
    .split 2705 (.direct (.right 5540523064040)) <|
    .split 2998 (.direct (.right 6174423540304)) <|
    .split 3291 (.direct (.right 7444909928629)) <|
    .split 3437 (.direct (.right 8723138794255)) <|
    .direct (.right 9362483980393)⟩

theorem pass43 : data43.pass 43 = true := by decide +kernel

def data44 : Data :=
  ⟨⟨⟨349250203449,349250403450,true⟩,
    ⟨58215443620,58215643621,true⟩,⟨181860006675477,181862006675478,true⟩,
    ⟨52250203449,52250403450,true⟩,
    ⟨⟨348308468487,348308668488,true⟩,⟨57150511566,57150711567,true⟩,
     ⟨2767399295,2767409296,true⟩,⟨2450295065,2450305066,true⟩⟩,
    ⟨881627906976,883720930233,true⟩,1216,1217⟩,
    -2979,
    .split (-2886) (.direct .tangent) <|
    .split (-2793) (.direct .tangent) <|
    .split (-2607) (.direct .tangent) <|
    .split (-2421) (.direct .tangent) <|
    .split (-2235) (.direct .tangent) <|
    .split (-1863) (.direct .tangent) <|
    .split (-1490) (.direct .tangent) <|
    .split (-1118) (.direct .tangent) <|
    .split (-745) (.direct .tangent) <|
    .split (-373) (.direct .tangent) <|
    .split 0 (.direct .tangent) <|
    .split 150 (.direct .tangent) <|
    .split 301 (.direct .tangent) <|
    .split 452 (.direct .tangent) <|
    .split 603 (.direct .tangent) <|
    .split 753 (.direct .tangent) <|
    .split 828 (.direct .tangent) <|
    .split 904 (.direct .quadratic) <|
    .split 979 (.direct .quadratic) <|
    .split 1055 (.direct .quadratic) <|
    .split 1092 (.direct .quadratic) <|
    .split 1130 (.direct .quadratic) <|
    .split 1168 (.direct .quadratic) <|
    .split 1187 (.direct .quadratic) <|
    .split 1196 (.direct .quadratic) <|
    .split 1201 (.direct .quadratic) <|
    .split 1206 (.direct .quadratic) <|
    .split 1227 (.deriv 1206 20) <|
    .split 1229 (.direct (.right 42195859092)) <|
    .split 1231 (.direct (.right 50248173930)) <|
    .split 1236 (.direct (.right 58302223721)) <|
    .split 1240 (.direct (.right 78444915193)) <|
    .split 1245 (.direct (.right 94566822172)) <|
    .split 1254 (.direct (.right 114728851523)) <|
    .split 1263 (.direct (.right 151047345577)) <|
    .split 1272 (.direct (.right 187400078199)) <|
    .split 1281 (.direct (.right 223786733506)) <|
    .split 1300 (.direct (.right 260206998889)) <|
    .split 1318 (.direct (.right 337203211537)) <|
    .split 1337 (.direct (.right 410281302401)) <|
    .split 1374 (.direct (.right 487558377493)) <|
    .split 1410 (.direct (.right 638445095288)) <|
    .split 1447 (.direct (.right 785745319952)) <|
    .split 1521 (.direct (.right 937624006336)) <|
    .split 1594 (.direct (.right 1242790863397)) <|
    .split 1668 (.direct (.right 1545566404626)) <|
    .split 1742 (.direct (.right 1854122782308)) <|
    .split 1816 (.direct (.right 2164209617973)) <|
    .split 1963 (.direct (.right 2475721724297)) <|
    .split 2110 (.direct (.right 3098390253759)) <|
    .split 2257 (.direct (.right 3725636819393)) <|
    .split 2405 (.direct (.right 4356890119601)) <|
    .split 2552 (.direct (.right 4995992219548)) <|
    .split 2699 (.direct (.right 5633887674669)) <|
    .split 2994 (.direct (.right 6274525918985)) <|
    .split 3289 (.direct (.right 7567237668754)) <|
    .direct (.right 8867780012031)⟩

theorem pass44 : data44.pass 44 = true := by decide +kernel

def data45 : Data :=
  ⟨⟨⟨345292416136,345292616137,true⟩,
    ⟨57553909805,57554109806,true⟩,⟨185561233222347,185563233222347,true⟩,
    ⟨51792416136,51792616137,true⟩,
    ⟨⟨344379525193,344379725194,true⟩,⟨56524655734,56524855735,true⟩,
     ⟨2704642090,2704652091,true⟩,⟨2401788897,2401798898,true⟩⟩,
    ⟨884318181818,886363636364,true⟩,1202,1203⟩,
    -3004,
    .split (-2911) (.direct .tangent) <|
    .split (-2817) (.direct .tangent) <|
    .split (-2629) (.direct .tangent) <|
    .split (-2441) (.direct .tangent) <|
    .split (-2253) (.direct .tangent) <|
    .split (-1878) (.direct .tangent) <|
    .split (-1502) (.direct .tangent) <|
    .split (-1127) (.direct .tangent) <|
    .split (-751) (.direct .tangent) <|
    .split (-376) (.direct .tangent) <|
    .split 0 (.direct .tangent) <|
    .split 149 (.direct .tangent) <|
    .split 298 (.direct .tangent) <|
    .split 447 (.direct .tangent) <|
    .split 596 (.direct .tangent) <|
    .split 745 (.direct .tangent) <|
    .split 819 (.direct .tangent) <|
    .split 894 (.direct .quadratic) <|
    .split 968 (.direct .quadratic) <|
    .split 1043 (.direct .quadratic) <|
    .split 1080 (.direct .quadratic) <|
    .split 1117 (.direct .quadratic) <|
    .split 1154 (.direct .quadratic) <|
    .split 1173 (.direct .quadratic) <|
    .split 1182 (.direct .quadratic) <|
    .split 1187 (.direct .quadratic) <|
    .split 1192 (.direct .quadratic) <|
    .split 1213 (.deriv 1192 20) <|
    .split 1217 (.direct (.right 43956992333)) <|
    .split 1222 (.direct (.right 60215177762)) <|
    .split 1226 (.direct (.right 80547854706)) <|
    .split 1231 (.direct (.right 96821916452)) <|
    .split 1240 (.direct (.right 117174345652)) <|
    .split 1250 (.direct (.right 153836131706)) <|
    .split 1259 (.direct (.right 194612443843)) <|
    .split 1268 (.direct (.right 231347662469)) <|
    .split 1287 (.direct (.right 268117161001)) <|
    .split 1305 (.direct (.right 345852798632)) <|
    .split 1324 (.direct (.right 419634027271)) <|
    .split 1361 (.direct (.right 497655994346)) <|
    .split 1398 (.direct (.right 650000903515)) <|
    .split 1435 (.direct (.right 802867293968)) <|
    .split 1509 (.direct (.right 956235790435)) <|
    .split 1583 (.direct (.right 1264405664665)) <|
    .split 1657 (.direct (.right 1574371291069)) <|
    .split 1731 (.direct (.right 1886004916764)) <|
    .split 1805 (.direct (.right 2199189276811)) <|
    .split 1953 (.direct (.right 2513816680124)) <|
    .split 2101 (.direct (.right 3147012764702)) <|
    .split 2249 (.direct (.right 3784893026468)) <|
    .split 2398 (.direct (.right 4426863898514)) <|
    .split 2546 (.direct (.right 5076793637069)) <|
    .split 2694 (.direct (.right 5725525414898)) <|
    .split 2991 (.direct (.right 6377041162234)) <|
    .split 3287 (.direct (.right 7691642309817)) <|
    .direct (.right 9009690054759)⟩

theorem pass45 : data45.pass 45 = true := by decide +kernel

def data : ℕ → Data
  | 41 => data41
  | 42 => data42
  | 43 => data43
  | 44 => data44
  | _ => data45

theorem pass {n : ℕ} (hn : 41 ≤ n) (hu : n ≤ 45) : (data n).pass n = true := by
  interval_cases n
  · exact pass41
  · exact pass42
  · exact pass43
  · exact pass44
  · exact pass45

end SphericalCovering.ChartEarly.Concentration.ExitMesh
