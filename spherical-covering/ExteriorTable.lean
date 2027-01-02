module

public import ExteriorInterval

@[expose] public section

/-! Kernel replay of the nine strips needed from dimension 41 on. The
coordinates split in either x or s in units of 10⁻⁷. At each leaf,
the triples are (y endpoint × 10⁵, 10h, 4z). The adjoining boundaries
are included in both closed boxes. -/
namespace SphericalCovering.ExteriorHigh.Weights.Arithmetic.Extended.Replay

private def cell (l r : ℕ) : FixedBox := ⟨l*100000,r*100000,true⟩

private def tree600 : Tree :=
  .cap 5600000
    (.dim 121951
      (.leaf [⟨85383,20,2⟩])
      (.leaf [⟨25596,12,0⟩,⟨76589,12,0⟩,⟨105681,9,0⟩]))
    (.dim 121951
      (.leaf [⟨23302,28,0⟩,⟨67530,24,0⟩,⟨97789,16,0⟩])
      (.cap 5800000
        (.dim 182927
          (.leaf [⟨102286,16,0⟩])
          (.leaf [⟨43520,12,0⟩,⟨113681,12,0⟩]))
        (.dim 182927
          (.leaf [⟨35778,20,0⟩,⟨99282,16,0⟩,⟨110350,12,1⟩])
          (.cap 5900000
            (.leaf [⟨31793,16,0⟩,⟨87664,12,0⟩,⟨117954,9,0⟩])
            (.leaf [⟨8164,16,0⟩,⟨18029,16,0⟩,⟨31553,12,0⟩,⟨52971,12,0⟩,⟨84949,12,0⟩,⟨122937,9,0⟩])))))

set_option maxHeartbeats 10000000 in
private theorem replay600 :
    tree600.accept (cell 0 243903) (cell 5200000 6000000) = true := by
  decide +kernel

private def tree620 : Tree :=
  .dim 121951
    (.dim 60975
      (.leaf [⟨88325,28,1⟩])
      (.leaf [⟨46449,28,0⟩,⟨104305,20,0⟩]))
    (.dim 182927
      (.cap 6100000
        (.leaf [⟨24558,20,0⟩,⟨63471,16,0⟩,⟨114302,16,0⟩])
        (.dim 152439
          (.leaf [⟨56171,24,0⟩,⟨111470,16,0⟩])
          (.leaf [⟨24622,20,0⟩,⟨59987,16,0⟩,⟨111099,16,0⟩,⟨118927,9,0⟩])))
      (.cap 6100000
        (.dim 213415
          (.leaf [⟨26051,16,0⟩,⟨64355,16,0⟩,⟨119251,12,0⟩,⟨121251,9,0⟩])
          (.cap 6050000
            (.leaf [⟨25448,16,0⟩,⟨63665,12,0⟩,⟨117097,12,0⟩,⟨125279,6,0⟩])
            (.leaf [⟨13997,16,0⟩,⟨31360,12,0⟩,⟨57020,12,0⟩,⟨91106,12,0⟩,⟨127962,9,0⟩])))
        (.dim 213415
          (.cap 6150000
            (.leaf [⟨21229,16,0⟩,⟨51995,16,0⟩,⟨93902,12,0⟩,⟨123514,12,0⟩])
            (.leaf [⟨9853,16,0⟩,⟨22569,16,0⟩,⟨39557,16,0⟩,⟨61196,16,0⟩,⟨87823,12,0⟩,⟨118335,12,0⟩,⟨126112,12,0⟩]))
          (.cap 6150000
            (.dim 228659
              (.leaf [⟨23835,16,0⟩,⟨54900,16,0⟩,⟨97497,12,0⟩,⟨127115,12,0⟩])
              (.leaf [⟨13789,16,0⟩,⟨30691,12,0⟩,⟨53749,12,0⟩,⟨82619,12,0⟩,⟨112315,12,0⟩,⟨130734,9,0⟩]))
            (.dim 228659
              (.leaf [⟨12174,16,0⟩,⟨26883,16,0⟩,⟨44581,16,0⟩,⟨67231,12,0⟩,⟨93648,12,0⟩,⟨119100,12,0⟩,⟨129846,12,0⟩])
              (.cap 6175000
                (.leaf [⟨12376,16,0⟩,⟨26396,16,0⟩,⟨45373,12,0⟩,⟨69738,12,0⟩,⟨96492,12,0⟩,⟨121599,9,0⟩,⟨132001,9,0⟩])
                (.dim 236281
                  (.leaf [⟨17474,16,0⟩,⟨37976,16,0⟩,⟨65030,12,0⟩,⟨95961,12,0⟩,⟨124057,12,0⟩,⟨131567,9,0⟩])
                  (.cap 6187500
                    (.leaf [⟨17099,16,0⟩,⟨38312,12,0⟩,⟨66316,12,0⟩,⟨97406,12,0⟩,⟨126172,9,0⟩,⟨132640,9,0⟩])
                    (.leaf [⟨14588,16,0⟩,⟨31755,12,0⟩,⟨54379,12,0⟩,⟨80913,12,0⟩,⟨106524,12,0⟩,⟨128751,9,0⟩,⟨133363,9,0⟩])))))))))

set_option maxHeartbeats 10000000 in
private theorem replay620 :
    tree620.accept (cell 0 243903) (cell 6000000 6200000) = true := by
  decide +kernel

private def tree630 : Tree :=
  .dim 100000
    (.leaf [⟨29044,28,0⟩,⟨93320,28,0⟩,⟨101852,20,1⟩])
    (.dim 150000
      (.leaf [⟨12600,24,0⟩,⟨29834,24,0⟩,⟨55177,20,0⟩,⟨92926,20,0⟩,⟨115199,16,0⟩])
      (.dim 175000
        (.leaf [⟨11416,20,0⟩,⟨26074,20,0⟩,⟨44766,20,0⟩,⟨68531,16,0⟩,⟨98063,16,0⟩,⟨121772,16,0⟩])
        (.cap 6250000
          (.leaf [⟨11757,20,0⟩,⟨26407,16,0⟩,⟨46130,16,0⟩,⟨71523,16,0⟩,⟨99094,16,0⟩,⟨125401,12,0⟩])
          (.dim 187500
            (.leaf [⟨19497,20,0⟩,⟨43761,16,0⟩,⟨76041,16,0⟩,⟨111451,16,0⟩,⟨124777,12,0⟩])
            (.cap 6275000
              (.leaf [⟨19284,20,0⟩,⟨45268,16,0⟩,⟨78298,16,0⟩,⟨113184,12,0⟩,⟨126571,12,0⟩])
              (.leaf [⟨13990,20,0⟩,⟨31344,16,0⟩,⟨53598,16,0⟩,⟨79141,16,0⟩,⟨104094,12,0⟩,⟨127066,12,0⟩,⟨127903,12,0⟩]))))))

set_option maxHeartbeats 10000000 in
private theorem replay630 :
    tree630.accept (cell 0 200000) (cell 6200000 6300000) = true := by
  decide +kernel

private def tree640 : Tree :=
  .dim 83333
    (.leaf [⟨36524,35,0⟩,⟨100535,24,0⟩])
    (.dim 125000
      (.leaf [⟨20691,28,0⟩,⟨51239,24,0⟩,⟨98532,24,0⟩,⟨112695,16,0⟩])
      (.dim 145833
        (.leaf [⟨17147,24,0⟩,⟨39743,24,0⟩,⟨69941,20,0⟩,⟨106834,20,0⟩,⟨118625,12,0⟩])
        (.cap 6350000
          (.leaf [⟨17597,24,0⟩,⟨41600,20,0⟩,⟨72594,20,0⟩,⟨109841,16,0⟩,⟨121744,12,0⟩])
          (.dim 156250
            (.leaf [⟨24168,24,0⟩,⟨56802,20,0⟩,⟨97119,20,0⟩,⟨121308,16,0⟩])
            (.leaf [⟨14560,24,0⟩,⟨32984,20,0⟩,⟨55798,20,0⟩,⟨80663,16,0⟩,⟨107047,16,0⟩,⟨124239,16,0⟩])))))

set_option maxHeartbeats 10000000 in
private theorem replay640 :
    tree640.accept (cell 0 166667) (cell 6300000 6400000) = true := by
  decide +kernel

private def tree650 : Tree :=
  .dim 62500
    (.leaf [⟨82718,40,0⟩,⟨97136,28,2⟩])
    (.dim 93750
      (.leaf [⟨43606,28,0⟩,⟨107336,24,0⟩])
      (.cap 6450000
        (.leaf [⟨25968,28,0⟩,⟨65444,24,0⟩,⟨114613,20,0⟩])
        (.dim 109375
          (.leaf [⟨50757,28,0⟩,⟨112016,20,0⟩])
          (.cap 6475000
            (.leaf [⟨40187,28,0⟩,⟨101157,24,0⟩,⟨115589,12,0⟩])
            (.leaf [⟨33278,28,0⟩,⟨81833,24,0⟩,⟨116699,16,0⟩])))))

set_option maxHeartbeats 10000000 in
private theorem replay650 :
    tree650.accept (cell 0 125000) (cell 6400000 6500000) = true := by
  decide +kernel

private def tree660 : Tree :=
  .dim 50000
    (.leaf [⟨95659,40,0⟩])
    (.dim 75000
      (.leaf [⟨54030,40,0⟩,⟨99431,20,0⟩,⟨104783,24,1⟩])
      (.cap 6550000
        (.leaf [⟨36454,28,0⟩,⟨101183,28,0⟩,⟨111096,28,1⟩])
        (.dim 87500
          (.leaf [⟨56588,28,0⟩,⟨104831,20,0⟩,⟨108919,20,1⟩])
          (.leaf [⟨36245,28,0⟩,⟨95731,28,0⟩,⟨106894,28,1⟩,⟨113155,28,1⟩]))))

set_option maxHeartbeats 10000000 in
private theorem replay660 :
    tree660.accept (cell 0 100000) (cell 6500000 6600000) = true := by
  decide +kernel

private def tree675 : Tree :=
  .dim 33333
    (.leaf [⟨79164,40,0⟩,⟨92962,40,2⟩])
    (.cap 6675000
      (.leaf [⟨44822,40,0⟩,⟨93391,24,0⟩,⟨104312,28,1⟩])
      (.dim 50000
        (.leaf [⟨86865,40,0⟩,⟨100168,24,1⟩])
        (.leaf [⟨41800,40,0⟩,⟨86377,28,0⟩,⟨100805,35,1⟩,⟨107008,35,1⟩])))

set_option maxHeartbeats 10000000 in
private theorem replay675 :
    tree675.accept (cell 0 66667) (cell 6600000 6750000) = true := by
  decide +kernel

private def tree690 : Tree :=
  .cap 6825000
    (.leaf [⟨10822,40,0⟩,⟨31976,40,0⟩,⟨78052,40,0⟩,⟨90521,40,1⟩,⟨100483,40,1⟩,⟨102606,40,1⟩])
    (.dim 25000
      (.leaf [⟨73274,40,0⟩,⟨92403,35,1⟩])
      (.cap 6862500
        (.leaf [⟨38898,40,0⟩,⟨79671,28,0⟩,⟨102506,40,1⟩,⟨103728,35,1⟩])
        (.leaf [⟨24613,40,0⟩,⟨76118,40,0⟩,⟨89662,40,1⟩,⟨99137,40,1⟩,⟨105011,40,1⟩])))

set_option maxHeartbeats 10000000 in
private theorem replay690 :
    tree690.accept (cell 0 50000) (cell 6750000 6900000) = true := by
  decide +kernel

private def tree700 : Tree :=
  .cap 6950000
    (.leaf [⟨27264,40,0⟩,⟨71108,35,0⟩,⟨92674,40,1⟩,⟨98303,35,1⟩])
    (.dim 16667
      (.leaf [⟨68246,40,0⟩,⟨89594,35,1⟩])
      (.cap 6975000
        (.leaf [⟨56831,40,0⟩,⟨89915,40,1⟩,⟨98967,35,1⟩])
        (.leaf [⟨43627,40,0⟩,⟨73645,40,1⟩,⟨93404,40,1⟩,⟨99718,35,1⟩])))

set_option maxHeartbeats 10000000 in
private theorem replay700 :
    tree700.accept (cell 0 33334) (cell 6900000 7000000) = true := by
  decide +kernel

private lemma region {a b : ℕ} {s : ℝ}
    (ha : (a:ℝ)/10000000 ≤ s) (hb : s ≤ (b:ℝ)/10000000) : (cell a b).Contains s := by
  intro _
  simp only [cell,FixedBox.S,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  constructor <;> linarith

private lemma entry {w a b m d : ℕ} {s : ℝ} {t : Tree}
    (check : t.accept (cell 0 w) (cell a b)) (hw : 10000000 ≤ w*m) (hd : m ≤ d+1)
    (ha : (a:ℝ)/10000000 ≤ s) (hb : s ≤ (b:ℝ)/10000000) : Covered (LinkBounds.x d) s := by
  have hx : 0 < LinkBounds.x d := by unfold LinkBounds.x;positivity
  have hx' : LinkBounds.x d ≤ w/10000000 := by
    unfold LinkBounds.x
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast hw.trans (Nat.mul_le_mul_left w hd)
  exact Tree.sound (region (by simpa using hx.le) hx') (region ha hb) hx check

/-- The x=0 face is included in each verified interval expression;
application to a dimension uses x>0 and requires no truncation at n=399. -/
theorem covered {d : ℕ} {s : ℝ} (hd : 40 ≤ d) (hs : 0.52 ≤ s)
    (ht : s ≤ ExteriorHigh.upper (d+1)) : Covered (LinkBounds.x d) s := by
  unfold ExteriorHigh.upper at ht
  by_cases h600 : s ≤ 0.600
  · exact entry replay600 (m := 41) (by decide) (by omega) (by push_cast;linarith only [hs])
      (by push_cast;linarith only [h600])
  by_cases h620 : s ≤ 0.620
  · exact entry replay620 (m := 41) (by decide) (by omega) (by push_cast;linarith only [h600])
      (by push_cast;linarith only [h620])
  split at ht
  · exact False.elim (h620 ht)
  by_cases h630 : s ≤ 0.630
  · exact entry replay630 (m := 50) (by decide) (by omega) (by push_cast;linarith only [h620])
      (by push_cast;linarith only [h630])
  split at ht
  · exact False.elim (h630 ht)
  by_cases h640 : s ≤ 0.640
  · exact entry replay640 (m := 60) (by decide) (by omega) (by push_cast;linarith only [h630])
      (by push_cast;linarith only [h640])
  split at ht
  · exact False.elim (h640 ht)
  by_cases h650 : s ≤ 0.650
  · exact entry replay650 (m := 80) (by decide) (by omega) (by push_cast;linarith only [h640])
      (by push_cast;linarith only [h650])
  split at ht
  · exact False.elim (h650 ht)
  by_cases h660 : s ≤ 0.660
  · exact entry replay660 (m := 100) (by decide) (by omega) (by push_cast;linarith only [h650])
      (by push_cast;linarith only [h660])
  split at ht
  · exact False.elim (h660 ht)
  by_cases h675 : s ≤ 0.675
  · exact entry replay675 (m := 150) (by decide) (by omega) (by push_cast;linarith only [h660])
      (by push_cast;linarith only [h675])
  split at ht
  · exact False.elim (h675 ht)
  by_cases h690 : s ≤ 0.690
  · exact entry replay690 (m := 200) (by decide) (by omega) (by push_cast;linarith only [h675])
      (by push_cast;linarith only [h690])
  split at ht
  · exact False.elim (h690 ht)
  by_cases h700 : s ≤ 0.700
  · exact entry replay700 (m := 300) (by decide) (by omega) (by push_cast;linarith only [h690])
      (by push_cast;linarith only [h700])
  exact False.elim (h700 ht)

/-- Unconditional closed-interval (L10) coverage. -/
theorem table {d : ℕ} {K : ℝ} (hd : 40 ≤ d) (hk : 1 < K) (hn : K < (d+1:ℕ))
    (hs : 0.52 ≤ ExteriorHigh.s (d+1) K) (ht : ExteriorHigh.s (d+1) K ≤ ExteriorHigh.upper (d+1)) :
    ∀ y ∈ Set.Icc 0 (Localization.radius (d+1) K),
      ∃ b : Band, b.Extended d K ∧ y ∈ Set.Icc b.lo b.hi :=
  (covered hd hs ht).extended hd ⟨by omega,hk,le_rfl,hn⟩ hs

end SphericalCovering.ExteriorHigh.Weights.Arithmetic.Extended.Replay
