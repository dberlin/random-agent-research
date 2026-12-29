module

public import ClockCompile

@[expose] public section
namespace ThresholdCounting.PhaseArithmetic
open ProductPanel

variable {X p s n k b r L e : ℕ}

private theorem arctan (big : 2 ≤ X) (hn : n ≤ X^10) :
    atS 8 n ≤ X^15 ∧ atB 8 n ≤ X^49 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 10 0 := ⟨by simpa using hn⟩
  have hs : atS 8 n ≤ X^15 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (atS 8 n) 15 0 := ⟨by simpa using hs⟩
  have a : powB 0 n ≤ X^47 := Pw.bound1 X _ big (by decide)
  have d : powB 8 (2*n) ≤ X^47 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (powB 0 n) 47 0 := ⟨by simpa using a⟩
  have : Pw X 1 (powB 8 (2*n)) 47 0 := ⟨by simpa using d⟩
  exact ⟨hs,Pw.bound1 X _ big (by decide)⟩

private theorem machin_price {a c : ℕ} (big : 2 ≤ X) (hn : n ≤ X^10)
    (ha : a ≤ X^15) (hc : c ≤ X^49) :
    2*((a+1)*n)+9 ≤ X^28 ∧
    2*sumB n c a + 3*(4*(2*((a+1)*n)+9)+5)^2 ≤ X^73 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 10 0 := ⟨by simpa using hn⟩
  have : Pw X 1 a 15 0 := ⟨by simpa using ha⟩
  have : Pw X 1 c 49 0 := ⟨by simpa using hc⟩
  exact ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

private theorem machin (big : 2 ≤ X) (hp : p ≤ X^9) :
    mcS p ≤ X^28 ∧ mcB p ≤ X^73 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 p 9 0 := ⟨by simpa using hp⟩
  have hn : p+16 ≤ X^10 := Pw.bound1 X _ big (by decide)
  obtain ⟨hs,hb⟩ := arctan big hn
  exact machin_price big hn hs hb

private theorem series (big : 2 ≤ X) (hs : s ≤ X^30) (hn : n ≤ X^10) :
    serS s n ≤ X^53 ∧ serB s n ≤ X^129 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 s 30 0 := ⟨by simpa using hs⟩
  have : Pw X 1 n 10 0 := ⟨by simpa using hn⟩
  have hc : serC s n ≤ X^32 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (serC s n) 32 0 := ⟨by simpa using hc⟩
  have h : serS s n ≤ X^53 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (serS s n) 53 0 := ⟨by simpa using h⟩
  have hg : serG s n ≤ X^55 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (serG s n) 55 0 := ⟨by simpa using hg⟩
  exact ⟨h,Pw.bound1 X _ big (by decide)⟩

private theorem angle {a c : ℕ} (big : 2 ≤ X) (hs : a ≤ X^28) (hc : c ≤ X^73)
    (hb : b ≤ X^6) : 1+a+b ≤ X^30 ∧ c + 4*(4*(1+a+b)+5)^2 ≤ X^80 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 b 6 0 := ⟨by simpa using hb⟩
  have : Pw X 1 a 28 0 := ⟨by simpa using hs⟩
  have : Pw X 1 c 73 0 := ⟨by simpa using hc⟩
  exact ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

private theorem turn_price {a c : ℕ} (big : 2 ≤ X) (hp : p ≤ X^9)
    (ha : a ≤ X^80) (hs : s ≤ X^53) (hc : c ≤ X^129) :
    s+(p+6) ≤ X^54 ∧ powB 1 p + a + c + 4*(4*(s+(p+6))+5)^2 ≤ X^131 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 p 9 0 := ⟨by simpa using hp⟩
  have : Pw X 1 a 80 0 := ⟨by simpa using ha⟩
  have : Pw X 1 s 53 0 := ⟨by simpa using hs⟩
  have : Pw X 1 c 129 0 := ⟨by simpa using hc⟩
  exact ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

private theorem turn (big : 2 ≤ X) (hp : p ≤ X^9) (hb : b ≤ X^6) :
    turnS p b ≤ X^54 ∧ turnB p b ≤ X^131 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 p 9 0 := ⟨by simpa using hp⟩
  have hn : p+64 ≤ X^10 := Pw.bound1 X _ big (by decide)
  obtain ⟨hs,hc⟩ := machin big hp
  obtain ⟨ha,ho⟩ := angle big hs hc hb
  obtain ⟨hsize,hcost⟩ := series big ha hn
  exact turn_price big hp ho hsize hcost

private theorem finish {c t v a : ℕ} (big : 2 ≤ X) (hn : n ≤ X)
    (hc : c ≤ X^40) (ht : t ≤ X^131) (hv : v ≤ X^54) (ha : a ≤ X^30) :
    c + t + n*a ≤ X^133 ∧ pinB n + (4*(v+1)+3)^2 ≤ X^133 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 c 40 0 := ⟨by simpa using hc⟩
  have : Pw X 1 t 131 0 := ⟨by simpa using ht⟩
  have : Pw X 1 v 54 0 := ⟨by simpa using hv⟩
  have : Pw X 1 a 30 0 := ⟨by simpa using ha⟩
  exact ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

/-- Common compilation estimate for literal tables, fraction oracles and
integer scores. Operand size `b` and entry read cost `r` are independent. -/
theorem phase (big : 2 ≤ X) (hn : n ≤ X) (hL : L ≤ X) (hk : k ≤ X)
    (hs : s ≤ X^2) (hb : b ≤ X^3) (hr : r ≤ X^16) (hp : p ≤ X^9) :
    phaseEvalB k s r b p + n * repB n L L ≤ X^133 ∧
      pinB n + (phaseR s b p + 3)^2 ≤ X^133 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 s 2 0 := ⟨by simpa using hs⟩
  have : Pw X 1 b 3 0 := ⟨by simpa using hb⟩
  have : Pw X 1 r 16 0 := ⟨by simpa using hr⟩
  have hx : phaseX s b ≤ X^6 := Pw.bound1 X _ big (by decide)
  obtain ⟨hsize,hcost⟩ := turn big hp hx
  have hrp : repB n L L ≤ X^30 := Pw.bound1 X _ big (by decide)
  have cost : k * (s+2+(4*s+5)^2) + phaseReads k s + 6*(4*freqS s+5)^2 + r +
      (4*phaseX s b+5)^2 ≤ X^40 := Pw.bound1 X _ big (by decide)
  exact finish big hn cost hcost hsize hrp

/-- Precision from the actual packed-panel parameters. -/
theorem precision {B : ℕ} (big : 2 ≤ X) (hl : L ≤ X) (hB : B ≤ X) (he : e ≤ X)
    (hp : p ≤ 8*B^2*(L+1)*e+1) : p ≤ X^9 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hl⟩
  have : Pw X 1 B 1 0 := ⟨by simpa using hB⟩
  have : Pw X 1 e 1 0 := ⟨by simpa using he⟩
  exact hp.trans (Pw.bound1 X _ big (by decide))

end ThresholdCounting.PhaseArithmetic
