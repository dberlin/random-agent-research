module

public import Clock2Roster

@[expose] public section
namespace ThresholdCounting.RosterArithmetic
open ProductPanel
variable {X N K Q G D S B k : ℕ}

private theorem trial (big : 2 ≤ X) (hn : N ≤ X^41) : scanB N ≤ X^136 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 N 41 0 := ⟨by simpa using hn⟩
  have hs : lengthScan N ≤ X^132 := Pw.bound1 X _ big (by decide)
  have ho : opB (N+2) ≤ X^90 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (lengthScan N) 132 0 := ⟨by simpa using hs⟩
  have : Pw X 1 (opB (N+2)) 90 0 := ⟨by simpa using ho⟩
  have ht : trialB N ≤ X^135 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (trialB N) 135 0 := ⟨by simpa using ht⟩
  exact Pw.bound1 X _ big (by decide)

private theorem ranges (big : 2 ≤ X) (hk : K ≤ X^17) (hq : Q ≤ X^29)
    (hn : 32*(K+1)^2 ≤ X^41) : rangeReads K Q ≤ X^160 ∧ primeB K ≤ X^180 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 K 17 0 := ⟨by simpa using hk⟩
  have : Pw X 1 Q 29 0 := ⟨by simpa using hq⟩
  have : Pw X 1 (32*(K+1)^2) 41 0 := ⟨by simpa using hn⟩
  have : Pw X 1 (scanB (32*(K+1)^2)) 136 0 := ⟨by simpa using trial big hn⟩
  have hl : lengthScan (32*(K+1)^2) ≤ X^132 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (lengthScan (32*(K+1)^2)) 132 0 := ⟨by simpa using hl⟩
  exact ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

private theorem sample (big : 2 ≤ X) (hk : K ≤ X^17) (hq : Q ≤ X^29) (hg : G ≤ X^45) :
    sampB K Q G ≤ X^210 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 K 17 0 := ⟨by simpa using hk⟩
  have : Pw X 1 Q 29 0 := ⟨by simpa using hq⟩
  have : Pw X 1 G 45 0 := ⟨by simpa using hg⟩
  have hn : 32*(K+1)^2 ≤ X^41 := Pw.bound1 X _ big (by decide)
  obtain ⟨hr,hp⟩ := ranges big hk hq hn
  have ho : opB G ≤ X^96 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (opB G) 96 0 := ⟨by simpa using ho⟩
  have : Pw X 1 (32*(K+1)^2) 41 0 := ⟨by simpa using hn⟩
  have : Pw X 1 (rangeReads K Q) 160 0 := ⟨by simpa using hr⟩
  have : Pw X 1 (primeB K) 180 0 := ⟨by simpa using hp⟩
  exact Pw.bound1 X _ big (by decide)

private theorem rows (big : 2 ≤ X) (h : k ≤ X) (hs : S ≤ X^2) (hk : K ≤ X^17)
    (hq : Q ≤ X^29) (hd : D ≤ X^89) (hg : G ≤ X^45) : crowsB k S K Q G D ≤ X^220 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using h⟩
  have : Pw X 1 S 2 0 := ⟨by simpa using hs⟩
  have : Pw X 1 D 89 0 := ⟨by simpa using hd⟩
  have : Pw X 1 (sampB K Q G) 210 0 := ⟨by simpa using sample big hk hq hg⟩
  have hc : crawB k S K Q G ≤ X^211 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (crawB k S K Q G) 211 0 := ⟨by simpa using hc⟩
  exact Pw.bound1 X _ big (by decide)

private theorem bias_charge {a b c z : ℕ} (big : 2 ≤ X) (h : k ≤ X)
    (ha : a ≤ X^18) (hb : b ≤ X^20) (hc : c ≤ X^22) (hz : z ≤ X^12) :
    k * (0+a) + k * (0+a) + k * (2*b+c) + 9 * opB z + 2 * (8*z+13)^2 ≤ X^60 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using h⟩
  have : Pw X 1 a 18 0 := ⟨by simpa using ha⟩
  have : Pw X 1 b 20 0 := ⟨by simpa using hb⟩
  have : Pw X 1 c 22 0 := ⟨by simpa using hc⟩
  have : Pw X 1 z 12 0 := ⟨by simpa using hz⟩
  exact Pw.bound1 X _ big (by decide)

private theorem bias (big : 2 ≤ X) (h : k ≤ X) (hg : G ≤ X^6) : biasB k G ≤ X^60 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using h⟩
  have : Pw X 1 G 6 0 := ⟨by simpa using hg⟩
  refine bias_charge big h (a:=opB G) (b:=opB (G+6)) (c:=opB ((G+7)*k))
    (z:=8*(G+7)*(k+2)) ?_ ?_ ?_ ?_
  all_goals exact Pw.bound1 X _ big (by decide)

private theorem param_charge {a len t u v : ℕ} (big : 2 ≤ X) (h : k ≤ X) (hl : len ≤ X)
    (ha : a ≤ X^18) (ht : t ≤ X^9) (hu : u ≤ X^9) (hv : v ≤ X^9) :
    3*k + 7*len + k*(3*a+a) + len*(0+a) + 7*opB t +
      (8*t+13)^2 + v*(3*opB u) + opB u ≤ X^60 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using h⟩
  have : Pw X 1 len 1 0 := ⟨by simpa using hl⟩
  have : Pw X 1 a 18 0 := ⟨by simpa using ha⟩
  have : Pw X 1 t 9 0 := ⟨by simpa using ht⟩
  have : Pw X 1 u 9 0 := ⟨by simpa using hu⟩
  have : Pw X 1 v 9 0 := ⟨by simpa using hv⟩
  exact Pw.bound1 X _ big (by decide)

private theorem parameters {len : ℕ} (big : 2 ≤ X) (h : k ≤ X) (hl : len ≤ X) (hg : G ≤ X^6) :
    paramsB k len G ≤ X^60 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 G 6 0 := ⟨by simpa using hg⟩
  refine param_charge big h hl (a:=opB G) (t:=3*G+5) (u:=3*G+6) (v:=3*G+7) ?_ ?_ ?_ ?_
  all_goals exact Pw.bound1 X _ big (by decide)

private theorem roster (big : 2 ≤ X) (h : k ≤ X) (hs : S ≤ X^2) (hb : B ≤ X)
    (hd : D ≤ X^89) (hg : G ≤ X^6) {s : ℕ} (hr : crowsB k S K Q s D ≤ X^220) :
    rosterB2 k S B D K Q G s ≤ X^256 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using h⟩
  have : Pw X 1 S 2 0 := ⟨by simpa using hs⟩
  have : Pw X 1 B 1 0 := ⟨by simpa using hb⟩
  have : Pw X 1 D 89 0 := ⟨by simpa using hd⟩
  have : Pw X 1 (crowsB k S K Q s D) 220 0 := ⟨by simpa using hr⟩
  have hc := bias big h hg
  have : Pw X 1 (biasB k G) 60 0 := ⟨by simpa using hc⟩
  have hw : widthReads k (B^2) ≤ X^40 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (widthReads k (B^2)) 40 0 := ⟨by simpa using hw⟩
  exact Pw.bound1 X _ big (by decide)

/-- The four charges shared by all three versions of the counting clock.
`D` bounds draws before deduplication; only `h` controls compression. -/
theorem common {n len E sε cB h rc : ℕ} (big : 2 ≤ X) (hn : n ≤ X) (hkk : k ≤ X)
    (hlen : len ≤ X) (hs : S ≤ X^2) (he : E ≤ X) (hb : B ≤ X) (heps : sε ≤ X)
    (hcb : cB ≤ B^2) (hh : h ≤ D) (hrc : rc ≤ 4*B^2*E)
    (hk : K ≤ 4*(S+1)*(8*B^8*E)) (hq : Q ≤ 32*(8*B^8*E)^2)
    (hd : D ≤ B^2 * ((4*(S+1)*(8*B^8*E)) *
      (32*((4*(S+1)*(8*B^8*E))+1)^2 * (32*(8*B^8*E)^2)))) :
    32 * (n+1)^2 * (h+1) * rc ≤ X^133 ∧ sε + (4 + cB) ≤ X^133 ∧
    paramsB k len (sε+B^2+len+S+3) ≤ X^60 ∧
    rosterB2 k S B D K Q (sε+B^2+S+k+1) (S+32*(K+1)^2+Q+K+1) ≤ X^256 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hkk⟩
  have : Pw X 1 len 1 0 := ⟨by simpa using hlen⟩
  have : Pw X 1 S 2 0 := ⟨by simpa using hs⟩
  have : Pw X 1 E 1 0 := ⟨by simpa using he⟩
  have : Pw X 1 B 1 0 := ⟨by simpa using hb⟩
  have : Pw X 1 sε 1 0 := ⟨by simpa using heps⟩
  have hK : K ≤ X^17 := hk.trans (Pw.bound1 X _ big (by decide))
  have hQ : Q ≤ X^29 := hq.trans (Pw.bound1 X _ big (by decide))
  have hD : D ≤ X^89 := hd.trans (Pw.bound1 X _ big (by decide))
  have hR : rc ≤ X^5 := hrc.trans (Pw.bound1 X _ big (by decide))
  have hC : cB ≤ X^2 := hcb.trans (Nat.pow_le_pow_left hb 2)
  have : Pw X 1 h 89 0 := ⟨by simpa using hh.trans hD⟩
  have : Pw X 1 rc 5 0 := ⟨by simpa using hR⟩
  have : Pw X 1 cB 2 0 := ⟨by simpa using hC⟩
  have : Pw X 1 K 17 0 := ⟨by simpa using hK⟩
  have : Pw X 1 Q 29 0 := ⟨by simpa using hQ⟩
  have hg : sε+B^2+len+S+3 ≤ X^6 := Pw.bound1 X _ big (by decide)
  refine ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide),
    parameters big hkk hlen hg,roster big hkk hs hb hD ?_ (rows big hkk hs hK hQ hD ?_)⟩
  all_goals exact Pw.bound1 X _ big (by decide)

end ThresholdCounting.RosterArithmetic
