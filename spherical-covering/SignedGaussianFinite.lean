module

public import SignedGaussianCosts
public import SignedGaussianGrid7
public import SignedGaussianGrid9
public import SignedGaussianGrid13
public import SignedGaussianGrid20
public import SignedGaussianGrid32

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianFinite
open Real SignedGaussianKernel SignedGaussianCosts SignedGaussianCosts.F

/-! Finite frame calculation. V is a lower value in units of 10⁻⁸.
The logged target is in units of 10⁻⁷; the tests certify four additional
units throughout. Repeated ℓ-cells share the same checked Gaussian sum. -/

structure Grid where
  band : Band
  base : ℕ
  last : ℕ
  floor : ℕ → ℕ
  valid : band.Valid
  size : band.G = 1500
  width : 2 ≤ band.B
  lower : ∀ i, base ≤ i → i ≤ last → (floor i:ℝ)/1000000000000 ≤ Band.sum valid i

def grid7 : Grid where
  band := SignedGaussianGrid7.band
  base := 219
  last := 327
  floor := SignedGaussianGrid7.floor
  valid := SignedGaussianGrid7.valid
  size := rfl
  width := by norm_num [SignedGaussianGrid7.band,Band.B]
  lower := fun _ hl hr => SignedGaussianGrid7.lower hl hr

def grid9 : Grid where
  band := SignedGaussianGrid9.band
  base := 136
  last := 229
  floor := SignedGaussianGrid9.floor
  valid := SignedGaussianGrid9.valid
  size := rfl
  width := by norm_num [SignedGaussianGrid9.band,Band.B]
  lower := fun _ hl hr => SignedGaussianGrid9.lower hl hr

def grid13 : Grid where
  band := SignedGaussianGrid13.band
  base := 80
  last := 141
  floor := SignedGaussianGrid13.floor
  valid := SignedGaussianGrid13.valid
  size := rfl
  width := by norm_num [SignedGaussianGrid13.band,Band.B]
  lower := fun _ hl hr => SignedGaussianGrid13.lower hl hr

def grid20 : Grid where
  band := SignedGaussianGrid20.band
  base := 45
  last := 82
  floor := SignedGaussianGrid20.floor
  valid := SignedGaussianGrid20.valid
  size := rfl
  width := by norm_num [SignedGaussianGrid20.band,Band.B]
  lower := fun _ hl hr => SignedGaussianGrid20.lower hl hr

def grid32 : Grid where
  band := SignedGaussianGrid32.band
  base := 8
  last := 47
  floor := SignedGaussianGrid32.floor
  valid := SignedGaussianGrid32.valid
  size := rfl
  width := by norm_num [SignedGaussianGrid32.band,Band.B]
  lower := fun _ hl hr => SignedGaussianGrid32.lower hl hr

structure Box where
  first : ℕ
  stop : ℕ
  N : ℕ
  v : ℕ
  price : ℕ

namespace Box
variable (b : Box)

def grid : Grid := if b.first < 36 then grid7 else if b.first < 52 then grid9 else
  if b.first < 80 then grid13 else if b.first < 128 then grid20 else grid32

def k : ℝ := b.first/4
def u : ℝ := b.stop/4
def V : ℝ := b.v/100000000
def ν := nat b.v/nat 100000000
def data : Data := ⟨b.grid.band,b.N,nat (b.first-4)/nat (b.first+4),1,nat 246/nat 1000⟩
def left : F := nat (4*b.N-b.stop)/nat (4*b.N) *
  (nat (b.stop-4)/nat 4+b.ν)/(nat (b.stop-4)/nat 4)^2
def right : F := nat (1596-b.first)/nat 1596 *
  (nat (b.first+4)/nat 4)/(nat (b.first-4)/nat 4)^2
def lo := 1500*b.left.p/b.left.q
def hi := (1500*b.right.p-1)/b.right.q
def ratio : F := 1+(nat (b.first-4)/nat 4)*b.ν/((nat (b.first-4)/nat 4+b.ν)*nat 399)
def height : F := (nat (b.N-1)/nat b.N)^2*nat b.stop/nat (b.stop-4)
def β : F := b.ratio*b.height
def target := nat (b.price+4)/nat 10000000

def cell (i : ℕ) := b.data.check i (b.grid.floor i) b.β b.target

def cells : ℕ → Bool
  | 0 => true
  | n+1 => cells n && b.cell (b.lo+n)

def test : Bool := decide (28 ≤ b.first ∧ b.first < b.stop ∧ b.stop ≤ 480 ∧
  200 ≤ b.N ∧ b.N ≤ 399 ∧ b.grid.base ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ b.grid.last) &&
  b.cells (b.hi+1-b.lo)

def lower (i : ℕ) := b.data.result i (b.β.val*b.grid.band.B/2*Band.sum b.grid.valid i)

variable {b : Box}
structure Range (b : Box) : Prop where
  start : 28 ≤ b.first
  order : b.first < b.stop
  stop : b.stop ≤ 480
  dim : 200 ≤ b.N
  top : b.N ≤ 399
  left : b.grid.base ≤ b.lo
  nonempty : b.lo ≤ b.hi
  right : b.hi ≤ b.grid.last

theorem range (ht : b.test) : b.Range := by
  obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := of_decide_eq_true h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

variable (hb : b.Range)
include hb

theorem data_valid : b.data.Valid := by
  refine ⟨b.grid.valid,hb.dim,b.grid.width,?_,?_⟩
  · simp only [data,val_div,val_nat]
    apply (div_le_one (by push_cast; positivity)).mpr
    exact_mod_cast (show b.first-4 ≤ b.first+4 by omega)
  exact (show (1:F).val ≤ 2 by norm_num).trans b.grid.width

theorem ratio_eq : b.ratio.val = 1+(b.k-1)*b.V/((b.k-1+b.V)*399) := by
  have hf := hb.start
  simp [ratio,ν,V,k,Nat.cast_sub (show 4 ≤ b.first by omega)]
  ring

theorem height_eq : b.height.val = (1-1/b.N)^2*b.u/(b.u-1) := by
  have hf := hb.start
  have hu := hb.order
  have hn := hb.dim
  have hn' : 0 < (b.N:ℝ) := by exact_mod_cast (show 0 < b.N by omega)
  have hu' : (4:ℝ) < b.stop := by exact_mod_cast (show 4 < b.stop by omega)
  have hδ : (b.stop:ℝ)-4 ≠ 0 := by linarith
  have hδ' : (b.stop:ℝ)/4-1 ≠ 0 := by linarith
  simp [height,u,Nat.cast_sub (show 4 ≤ b.stop by omega),Nat.cast_sub (show 1 ≤ b.N by omega)]
  field_simp

theorem W_eq : b.data.W.val = (b.k-1)/(b.k+1) := by
  have hf := hb.start
  simp [data,k,Nat.cast_sub (show 4 ≤ b.first by omega)]
  field_simp

theorem left_eq : b.left.val = (1-b.u/b.N)*(b.u-1+b.V)/(b.u-1)^2 := by
  have hf := hb.start
  have hu := hb.order
  have hu₁ := hb.stop
  have hn := hb.dim
  have hn' : 0 < (b.N:ℝ) := by exact_mod_cast (show 0 < b.N by omega)
  have hu' : (4:ℝ) < b.stop := by exact_mod_cast (show 4 < b.stop by omega)
  have hh : (b.stop:ℝ)/4-1 ≠ 0 := by linarith
  simp [left,ν,V,u,Nat.cast_sub (show 4 ≤ b.stop by omega),Nat.cast_sub (show b.stop ≤ 4*b.N by omega)]
  field_simp

theorem right_eq : b.right.val = (1-b.k/399)*(b.k+1)/(b.k-1)^2 := by
  have hf := hb.start
  have hu := hb.order
  have hu₁ := hb.stop
  have hf' : (4:ℝ) < b.first := by exact_mod_cast (show 4 < b.first by omega)
  have hh : (b.first:ℝ)/4-1 ≠ 0 := by linarith
  simp [right,k,Nat.cast_sub (show 4 ≤ b.first by omega),Nat.cast_sub (show b.first ≤ 1596 by omega)]
  field_simp
  ring

omit hb in
private lemma cells_all {n : ℕ} (ht : b.cells n) (i : ℕ) (hi : i < n) : b.cell (b.lo+i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hs,he⟩ := Bool.and_eq_true_iff.mp ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact he
    exact ih hs h

omit hb in
theorem table (ht : b.test) {i : ℕ} (hl : b.lo ≤ i) (hr : i ≤ b.hi) :
    ((b.price:ℝ)+4)/10000000 ≤ b.lower i := by
  have hp := range ht
  have hh := cells_all (b := b) (n := b.hi+1-b.lo) (Bool.and_eq_true_iff.mp ht).2 (i-b.lo) (by omega)
  rw [Nat.add_sub_of_le hl] at hh
  have hsum := b.grid.lower i (hp.left.trans hl) (hr.trans hp.right)
  rw [show ((b.price:ℝ)+4)/10000000 = b.target.val by simp [target]]
  exact Data.bound (data_valid hp) le_rfl (β := b.β) hh le_rfl hsum

omit hb in
theorem choose (ht : b.test) {e : ℝ}
    (hel : (1-b.u/b.N)*(b.u-1+b.V)/(b.u-1)^2 ≤ e)
    (her : e ≤ (1-b.k/399)*(b.k+1)/(b.k-1)^2) :
    ∃ i, b.lo ≤ i ∧ i ≤ b.hi ∧ b.grid.band.L i ≤ e ∧ e ≤ b.grid.band.R i ∧
      ((b.price:ℝ)+4)/10000000 ≤ b.lower i := by
  have hr := range ht
  rw [← left_eq hr] at hel
  rw [← right_eq hr] at her
  have hn := b.left.nonneg.trans hel
  have hlo : (b.lo:ℝ) ≤ e*1500 := by
    have hl := Nat.div_mul_le_self (1500*b.left.p) b.left.q
    have hh : (b.lo:ℝ) * b.left.q ≤ 1500*b.left.p := by exact_mod_cast hl
    rw [← le_div_iff₀ b.left.pos'] at hh
    refine hh.trans ?_
    rw [mul_div_assoc,mul_comm e]
    exact mul_le_mul_of_nonneg_left hel (by norm_num)
  have hhi : e*1500 ≤ ((b.hi+1:ℕ):ℝ) := by
    have hl : 1500*b.right.p ≤ (b.hi+1)*b.right.q := by
      have hh : 1500*b.right.p-1 < (b.hi+1)*b.right.q :=
        (Nat.div_lt_iff_lt_mul b.right.pos).mp (Nat.lt_succ_self b.hi)
      omega
    have hh : 1500*(b.right.p:ℝ) ≤ ((b.hi+1:ℕ):ℝ)*b.right.q := by exact_mod_cast hl
    rw [← div_le_iff₀ b.right.pos',mul_div_assoc] at hh
    rw [mul_comm e]
    exact (mul_le_mul_of_nonneg_left her (by norm_num : (0:ℝ) ≤ 1500)).trans hh
  let i := min b.hi ⌊e*1500⌋₊
  have hi : b.lo ≤ i := le_min hr.nonempty (Nat.le_floor hlo)
  have hi' : i ≤ b.hi := min_le_left _ _
  refine ⟨i,hi,hi',?_,?_,table ht hi hi'⟩
  · rw [Band.L,b.grid.size,Nat.cast_ofNat,div_le_iff₀ (by norm_num)]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  rw [Band.R,Band.L,b.grid.size,Nat.cast_ofNat,le_div_iff₀ (by norm_num)]
  unfold i
  rcases le_total b.hi ⌊e*1500⌋₊ with h|h
  · rw [min_eq_left h]; exact hhi
  rw [min_eq_right h,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

end Box

/-- (4k, 4u, N, floor(10⁸ V), floor(10⁷ B_f)). -/
def rows : List Box := [
  ⟨28,29,211,173153190,611987⟩, ⟨29,30,212,173489788,607846⟩,
  ⟨30,31,214,173836646,604501⟩, ⟨31,32,216,174169661,601287⟩,
  ⟨32,33,218,174489770,598219⟩, ⟨33,34,220,174797263,595465⟩,
  ⟨34,35,222,175093166,592596⟩, ⟨35,36,224,175378847,590084⟩,
  ⟨36,37,224,175604653,590186⟩, ⟨37,38,226,175870557,588780⟩,
  ⟨38,39,227,176104131,586731⟩, ⟨39,40,229,176352922,585409⟩,
  ⟨40,41,230,176569625,583539⟩, ⟨41,42,232,176803328,582386⟩,
  ⟨42,43,233,177006324,580713⟩, ⟨43,44,235,177227072,579751⟩,
  ⟨44,45,236,177416774,578150⟩, ⟨45,46,238,177625414,577237⟩,
  ⟨46,47,239,177803530,575846⟩, ⟨47,48,241,178000485,575137⟩,
  ⟨48,49,242,178169509,573803⟩, ⟨49,50,244,178357009,573134⟩,
  ⟨50,51,245,178515774,572030⟩, ⟨51,52,247,178693993,571587⟩,
  ⟨52,53,247,178821950,572605⟩, ⟨53,54,248,178969740,571827⟩,
  ⟨54,55,249,179112542,571072⟩, ⟨55,56,250,179252459,570337⟩,
  ⟨56,57,251,179389150,569754⟩, ⟨57,58,253,179544294,569651⟩,
  ⟨58,59,254,179674705,569108⟩, ⟨59,60,255,179801560,568441⟩,
  ⟨60,61,256,179925358,567934⟩, ⟨61,62,257,180047493,567444⟩,
  ⟨62,63,258,180166355,566971⟩, ⟨63,64,259,180281672,566513⟩,
  ⟨64,65,260,180394896,566068⟩, ⟨65,66,261,180507181,565635⟩,
  ⟨66,67,262,180615625,565213⟩, ⟨67,68,263,180723095,564802⟩,
  ⟨68,69,264,180827364,564400⟩, ⟨69,70,265,180928990,564187⟩,
  ⟨70,71,266,181030851,563804⟩, ⟨71,72,267,181129265,563615⟩,
  ⟨72,73,268,181226049,563248⟩, ⟨73,74,269,181321028,563079⟩,
  ⟨74,75,270,181414719,562726⟩, ⟨75,76,271,181505745,562574⟩,
  ⟨76,77,272,181595228,562233⟩, ⟨77,78,273,181683995,562097⟩,
  ⟨78,79,273,181749981,561436⟩, ⟨79,80,274,181836121,561318⟩,
  ⟨80,81,274,181899767,562258⟩, ⟨81,82,275,181982614,562255⟩,
  ⟨82,83,276,182063407,562260⟩, ⟨83,84,276,182123295,561773⟩,
  ⟨84,85,277,182202288,561792⟩, ⟨85,86,278,182280794,561816⟩,
  ⟨86,87,278,182335846,561354⟩, ⟨87,88,279,182412412,561390⟩,
  ⟨88,89,280,182486162,561431⟩, ⟨89,90,280,182540602,560989⟩,
  ⟨90,91,281,182611907,561041⟩, ⟨91,92,282,182682498,561096⟩,
  ⟨92,93,282,182733371,560673⟩, ⟨93,94,283,182803183,560839⟩,
  ⟨94,95,284,182870022,560908⟩, ⟨95,96,284,182917657,560503⟩,
  ⟨96,97,285,182984026,560579⟩, ⟨97,98,286,183050515,560657⟩,
  ⟨98,99,286,183096127,560375⟩, ⟨99,100,287,183160361,560461⟩,
  ⟨100,101,287,183203588,560080⟩, ⟨101,102,288,183264309,560172⟩,
  ⟨102,103,288,183306604,559912⟩, ⟨103,104,289,183368667,560011⟩,
  ⟨104,105,290,183429447,560110⟩, ⟨105,106,290,183469433,559865⟩,
  ⟨106,107,291,183527037,559971⟩, ⟨107,108,291,183565431,559735⟩,
  ⟨108,109,292,183623925,559846⟩, ⟨109,110,292,183661659,559500⟩,
  ⟨110,111,293,183716386,559734⟩, ⟨111,112,293,183752967,559395⟩,
  ⟨112,113,294,183808933,559635⟩, ⟨113,114,294,183843847,559303⟩,
  ⟨114,115,295,183898520,559548⟩, ⟨115,116,295,183932204,559221⟩,
  ⟨116,117,296,183985597,559346⟩, ⟨117,118,296,184017965,559150⟩,
  ⟨118,119,297,184069550,559278⟩, ⟨119,120,297,184102639,559089⟩,
  ⟨120,121,298,184152866,559220⟩, ⟨121,122,298,184184115,559037⟩,
  ⟨122,123,298,184214023,558857⟩, ⟨123,124,299,184262958,558994⟩,
  ⟨124,126,300,184301208,558950⟩, ⟨126,128,301,184379913,558921⟩,
  ⟨128,130,302,184454618,558508⟩, ⟨130,132,303,184528692,558620⟩,
  ⟨132,134,304,184601390,558650⟩, ⟨134,136,305,184672716,558685⟩,
  ⟨136,138,305,184724133,558309⟩, ⟨138,140,306,184794952,558450⟩,
  ⟨140,142,307,184861616,558504⟩, ⟨142,144,307,184908890,558149⟩,
  ⟨144,146,308,184972671,558308⟩, ⟨146,148,309,185037276,558376⟩,
  ⟨148,150,309,185081931,558040⟩, ⟨150,152,310,185142903,558216⟩,
  ⟨152,154,311,185202293,558296⟩, ⟨154,156,311,185244811,558076⟩,
  ⟨156,158,312,185302841,558165⟩, ⟨158,160,312,185341004,557955⟩,
  ⟨160,162,313,185398221,558052⟩, ⟨162,164,314,185453265,558253⟩,
  ⟨164,166,314,185490805,557956⟩, ⟨166,168,315,185544242,558164⟩,
  ⟨168,170,315,185578000,557875⟩, ⟨170,172,316,185632280,558090⟩,
  ⟨172,174,316,185664507,557809⟩, ⟨174,176,317,185714782,558030⟩,
  ⟨176,178,317,185747274,557756⟩, ⟨178,180,318,185798426,557983⟩,
  ⟨180,182,318,185827443,557823⟩, ⟨182,184,319,185876292,557947⟩,
  ⟨184,186,319,185905596,557794⟩, ⟨186,188,320,185953484,557921⟩,
  ⟨188,190,320,185981018,557774⟩, ⟨190,192,321,186025846,558016⟩,
  ⟨192,194,321,186054357,557764⟩, ⟨194,196,322,186098156,558010⟩,
  ⟨196,198,322,186126682,557875⟩, ⟨198,200,322,186150383,557630⟩,
  ⟨200,202,323,186194996,557883⟩, ⟨202,206,324,186227597,557891⟩,
  ⟨206,210,325,186294978,558027⟩, ⟨210,214,326,186358089,558055⟩,
  ⟨214,218,326,186404492,557832⟩, ⟨218,222,327,186466873,557874⟩,
  ⟨222,226,328,186527359,558038⟩, ⟨226,230,328,186568007,557720⟩,
  ⟨230,234,329,186624377,557897⟩, ⟨234,238,330,186681521,557960⟩,
  ⟨238,242,330,186716924,557779⟩, ⟨242,246,331,186772336,557851⟩,
  ⟨246,250,332,186823272,558047⟩, ⟨250,254,332,186857024,557762⟩,
  ⟨254,258,333,186908906,557966⟩, ⟨258,262,333,186941660,557813⟩,
  ⟨262,266,334,186988279,557902⟩, ⟨266,270,334,187019213,557758⟩,
  ⟨270,274,335,187063973,557977⟩, ⟨274,278,335,187093111,557717⟩,
  ⟨278,282,336,187138671,557942⟩, ⟨282,286,336,187165261,557814⟩,
  ⟨286,290,337,187208899,557919⟩, ⟨290,294,337,187233520,557798⟩,
  ⟨294,298,338,187278093,558034⟩, ⟨298,302,338,187300865,557919⟩,
  ⟨302,310,339,187333596,557918⟩, ⟨310,318,340,187397061,557931⟩,
  ⟨318,326,341,187455750,558081⟩, ⟨326,334,341,187498475,557892⟩,
  ⟨334,342,342,187556130,557930⟩, ⟨342,350,343,187611892,558103⟩,
  ⟨350,358,344,187664866,558152⟩, ⟨358,366,344,187699017,557995⟩,
  ⟨366,374,345,187750853,558187⟩, ⟨374,382,345,187780983,557911⟩,
  ⟨382,390,346,187830804,558114⟩, ⟨390,398,346,187858971,557981⟩,
  ⟨398,406,347,187903861,558060⟩, ⟨406,422,348,187939108,558151⟩,
  ⟨422,438,349,188006913,558130⟩, ⟨438,454,350,188072686,558259⟩,
  ⟨454,470,351,188134261,558263⟩, ⟨470,480,351,188183693,558154⟩]

/-- The constant endpoints of the finite part, in (U,N) order. -/
def joins : List (ℕ × ℕ) := [(8,216),(10,229),(12,241),(15,255),(18,267),(20,274),(24,284),
  (25,287),(30,297),(31,299),(40,312),(50,322),(120,351)]

def fits (b : Box) : Bool :=
  decide ((b.N ≤ 321 ∨ 3*(b.N-1) ≤ 5*b.first) ∧ (b.N ≤ 348 ∨ 6*(b.N-1) ≤ 5*b.first)) &&
  joins.all (fun x => decide (b.first < 4*x.1 → b.N ≤ x.2))

def chain : ℕ → List Box → Bool
  | i, [] => i == 480
  | i, b :: bs => (b.first == i) && fits b && chain b.stop bs

set_option maxRecDepth 4096 in
theorem connected : chain 28 rows := by decide +kernel

private lemma chain_cover {i : ℕ} {bs : List Box} {K : ℝ} (hc : chain i bs)
    (hi : (i:ℝ) < 4*K ∨ i = 28) (hK : K ≤ 120) :
    ∃ b ∈ bs, fits b ∧ (b.first = 28 ∨ b.k < K) ∧ K ≤ b.u := by
  induction bs generalizing i with
  | nil =>
    have he : i = 480 := eq_of_beq hc
    rcases hi with hi|hi
    · subst i; norm_num at hi; linarith
    · omega
  | cons b bs ih =>
    rw [chain,Bool.and_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at hc
    obtain ⟨⟨rfl,hf⟩,ht⟩ := hc
    rcases le_or_gt K b.u with hu|hu
    · refine ⟨b,List.mem_cons_self,hf,?_,hu⟩
      rcases hi with hi|hi
      · exact Or.inr (by unfold Box.k; linarith)
      exact Or.inl hi
    obtain ⟨d,hd,hh⟩ := ih ht (Or.inl (by unfold Box.u at hu; linarith))
    exact ⟨d,List.mem_cons_of_mem _ hd,hh⟩

inductive Available (K : ℝ) (n : ℕ) : Prop where
  | fixed {U N : ℕ} (hj : (U,N) ∈ joins) (hu : K ≤ U) (hn : N ≤ n)
  | first (hn : 321 ≤ n) (hu : K ≤ 0.15*n)
  | second (hn : 348 ≤ n) (hu : K ≤ 0.30*n)

theorem select {K : ℝ} {n : ℕ} (hk : 7 ≤ K) (hmax : n ≤ 399) (ha : Available K n) :
    ∃ b ∈ rows, b.k ≤ K ∧ K ≤ b.u ∧ b.N ≤ n := by
  have hn : (n:ℝ) ≤ 399 := by exact_mod_cast hmax
  have hK : K ≤ 120 := by
    cases ha with
    | @fixed U N hj hu _ =>
      have hu' : U ≤ 120 := by simp [joins] at hj; omega
      exact hu.trans (by exact_mod_cast hu')
    | first _ hu => linarith
    | second _ hu => linarith
  obtain ⟨b,hb,hf,hl,hu⟩ := chain_cover connected (Or.inr rfl) hK
  have hkl : b.k ≤ K := by
    rcases hl with hl|hl
    · unfold Box.k; rw [hl]; norm_num; exact hk
    exact hl.le
  refine ⟨b,hb,hkl,hu,?_⟩
  rw [fits,Bool.and_eq_true_iff,List.all_eq_true] at hf
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true hf.1
  cases ha with
  | @fixed U N hj hU hN =>
    have hh : b.first < 4*U → b.N ≤ N := of_decide_eq_true (hf.2 (U,N) hj)
    have hlt : b.first < 4*U := by
      rcases hl with hl|hl
      · have h8 : 8 ≤ U := by simp [joins] at hj; omega
        omega
      unfold Box.k at hl
      exact_mod_cast (show (b.first:ℝ) < 4*(U:ℝ) by linarith)
    exact (hh hlt).trans hN
  | first hN hU =>
    rcases hl with hl|hl
    · omega
    have hh : 5*b.first < 3*n := by
      unfold Box.k at hl
      exact_mod_cast (show 5*(b.first:ℝ) < 3*(n:ℝ) by linarith)
    omega
  | second hN hU =>
    rcases hl with hl|hl
    · omega
    have hh : 5*b.first < 6*n := by
      unfold Box.k at hl
      exact_mod_cast (show 5*(b.first:ℝ) < 6*(n:ℝ) by linarith)
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem certified : rows.all Box.test := by decide +kernel

theorem checked {b : Box} (hb : b ∈ rows) : b.test := List.all_eq_true.mp certified b hb

theorem table {b : Box} (hb : b ∈ rows) {i : ℕ} (hl : b.lo ≤ i) (hr : i ≤ b.hi) :
    ((b.price:ℝ)+4)/10000000 ≤ b.lower i := Box.table (checked hb) hl hr

end SphericalCovering.SignedGaussianFinite
