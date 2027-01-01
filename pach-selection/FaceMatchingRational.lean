module

public import FaceMatchingMesh

@[expose] public section
namespace PachSelection.Orthant.Matching.Rational

/-- Candidate square-root endpoints only. The inequalities they
participate in are checked in exact arithmetic, not trusted enclosures. -/
def bracket (x : ℚ) := (Nat.sqrt ((x.num.toNat * 100000000)/x.den) : ℚ)/10000

def xc (l H o P : ℚ) := max (H-o) (P-l)
def xf (l H o P : ℚ) := max 0 (max (l-P) (o-H))
def pm (l : ℚ) := min (0.4225*l^2) (0.2464*(l+0.12-0.2464))
def kc (l : ℚ) := max (2*0.2464^2) ((0.3728-l)^2)
def lb (l H o P : ℚ) :=
  min ((o-H)*(1-(l+o)^2)) ((o-H)*(1-(H+P)^2))+2*pm l-(0.3728-l)^2/2-2*(H+P)*0.2464^2
def eb (l H o P : ℚ) :=
  max ((H+P)-2*pm l+(0.3728-l)^2/2+xc l H o P*kc l)
    (-(l+o)*(1-xc l H o P^2)+2*0.2464^2+(0.3728-l)^2/2+xc l H o P*kc l)
def gb (l H o P : ℚ) :=
  max (-lb l H o P) (max 0 (P-l)+2*0.2464^2+(0.3728-l)^2/2+(H+P)*(0.3728-l)^2)
def dm (l H o P : ℚ) :=
  (1-(H+P)^2)*(1-xc l H o P^2)-4*(1+H^2)*0.2464^2+8*min (H*pm l) (l*pm l)-
    2*(1+P^2)*(0.3728-l)^2-2*P*(0.3728-l)^2

def check (l H o P U V d W e : ℚ) : Bool :=
  let E := eb l H o P
  let G := gb l H o P
  let N := max 0 (-lb l H o P)
  let T := ((E/V)^2+(G/U)^2+(E/V)*(G/U))/3
  let R := 1+l^2-P^2-2*0.2464^2-(0.3728-l)
  decide (0 < U ∧ 0 < V ∧ 0 < d ∧ 0 ≤ W ∧ 0 ≤ e ∧
    U^2 ≤ 1-(H+P)^2 ∧ V^2 ≤ 1-xc l H o P^2 ∧ d^2 ≤ dm l H o P ∧
    1-xf l H o P^2 ≤ W^2 ∧ (1-xf l H o P^2)*(1-(l+o)^2) ≤ e^2 ∧ 0 ≤ R ∧
    H*W*(1.571+N/(U*d))*max (d+T/d) (e+T/e) < R*U*(U+V)/2-H*N)

def evaluate (l H o P : ℚ) : Bool :=
  check l H o P (bracket (1-(H+P)^2)) (bracket (1-xc l H o P^2)) (bracket (dm l H o P))
    (bracket (1-xf l H o P^2)+0.0001) (bracket ((1-xf l H o P^2)*(1-(l+o)^2))+0.0001)

def cell (i j : ℕ) : Bool := evaluate ((i:ℚ)*0.02) (min (((i:ℚ)+1)*0.02) 0.3728)
  ((j:ℚ)*0.02) (min (((j:ℚ)+1)*0.02) 0.255)

lemma check_sound {l H o P U V d W e : ℚ} (h : check l H o P U V d W e = true) :
    Certificate l H o P U V d W e := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := h
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃
  · exact_mod_cast h₄
  · exact_mod_cast h₅
  · exact_mod_cast h₆
  · unfold xcap; unfold xc at h₇; exact_mod_cast h₇
  · unfold detMin xcap prodMin
    unfold dm xc pm at h₈
    have hh := (Rat.cast_le (K := ℝ)).mpr h₈
    push_cast at hh
    exact hh
  · unfold xfloor; unfold xf at h₉; exact_mod_cast h₉
  · unfold xfloor; unfold xf at h₁₀; exact_mod_cast h₁₀
  · have hh := (Rat.cast_le (K := ℝ)).mpr h₁₁
    push_cast at hh
    exact hh
  dsimp only [eBound,gBound,leftBound,xcap,prodMin,kcap]
  unfold eb gb lb xc pm kc at h₁₂
  have hh := (Rat.cast_lt (K := ℝ)).mpr h₁₂
  push_cast at hh
  exact hh

lemma evaluate_sound {l H o P : ℚ} (h : evaluate l H o P = true) :
    ∃ U V d W e, Certificate l H o P U V d W e := by
  unfold evaluate at h
  exact ⟨_,_,_,_,_,check_sound h⟩

lemma table_of_cells (hc : ∀ i j : ℕ, i ≤ 18 → j ≤ 12 → cell i j = true) : Table := by
  intro i j hi hj
  have h := hc i j hi hj
  unfold cell at h
  have hh := evaluate_sound h
  push_cast at hh
  exact hh

end PachSelection.Orthant.Matching.Rational
