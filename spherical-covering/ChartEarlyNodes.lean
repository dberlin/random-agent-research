module

public import ChartEarly

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly
open Real Set ChartGaussian ChartGaussian.Direct

variable {n j : ℕ} {x y ρ a m u r ε l μ : ℝ}

/-- The row group supplies only a rounded upper bound on the square root
at its left edge. The other summand uses its right edge. -/
theorem coefficient (hn : 41 ≤ n) (hρ : ρ^2/((n:ℝ)-2) ∈ Icc (x^2) (y^2)) (ha : 0 ≤ a)
    (ha' : 2*((n:ℝ)-2)*(1-((n:ℝ)-2)/n*x^2) ≤ (n-1:ℝ)*a^2) :
    A₀ n ρ (1/100) ≤ a + ((n:ℝ)-2)*y^2/((n:ℝ)^2*(1/100)) := by
  have hn' : (41:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-2 := by linarith
  have he : 0 < (n:ℝ)-1 := by linarith
  rw [mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd] at hρ
  refine add_le_add ?_ (div_le_div_of_nonneg_right (by linarith only [hρ.2]) (by positivity))
  rw [kappa,sqrt_le_iff,div_le_iff₀ he]
  refine ⟨ha,?_⟩
  have h := div_le_div_of_nonneg_right hρ.1 (Nat.cast_nonneg n (α := ℝ))
  rw [div_mul_eq_mul_div,mul_comm _ (x^2)] at ha'
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (by positivity)).trans
    (ha'.trans_eq (mul_comm _ _))

/-- Data shared by consecutive mean and row cells. `pick` requests the
second majorant; the transverse cutoff is enforced independently. -/
structure Group where
  s : ℝ
  top : ℝ
  drift : ℝ
  R : ℝ
  C : ℝ
  pick : ℕ → Bool

namespace Group
variable (G : Group)

def floor := 1-min G.s (G.top+G.drift)
def upper (n : ℕ) := n*G.top/(n-1:ℝ)

def pair (n : ℕ) (u : ℝ) (j : ℕ) : ℝ × ℝ :=
  let t := node j
  let b := G.upper n
  if j = 0 then (ChartRefine.mu n u, (u-1)/(n-1:ℝ))
  else if G.pick j ∧ G.R ≤ 1 ∧ 1/50 < b-t*G.R*G.C then
    (b-t*G.R*G.C,1-b+t*G.R*(G.C/n-1/100))
  else ((1-t)*b,(1-t)*(1-b)+t*G.floor)

def grid (n : ℕ) (u : ℝ) : Grid := ⟨fun j => (G.pair n u j).1,fun j => (G.pair n u j).2⟩

/-- The zero node keeps the actual regular form; positive nodes either
reduce to the rank-one integral or lie within the propagated series. -/
def Safe (n : ℕ) (u r ε ρ : ℝ) (j : ℕ) (p : ℝ × ℝ) : Prop :=
  ScalarNode ⟨fun _ => p.1,fun _ => p.2⟩ n u r ε ρ j ∧ 0 ≤ p.1 ∧
    (j = 0 ∨ p.1 = 0 ∨ p.2/(p.1+p.2) ∈ Icc (0:ℝ) (975/1000))

private lemma series (hm : 0 ≤ m) (ha : 0 < a) (h : a ≤ 39*m) :
    a/(m+a) ∈ Icc (0:ℝ) (975/1000) := by
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma knots (hj : j ≤ 24) : 0 ≤ node j ∧ (node j = 1 ∨ node j ≤ 15/16) := by
  by_cases h : j = 24
  · norm_num [h,node]
  have hu : (j:ℝ) ≤ 23 := by exact_mod_cast (show j ≤ 23 by omega)
  have hl : (0:ℝ) ≤ j := Nat.cast_nonneg _
  unfold node
  split
  · next h =>
    have : (j:ℝ) ≤ 16 := by exact_mod_cast h
    exact ⟨by linarith,Or.inr (by linarith)⟩
  · next h =>
    have : (16:ℝ) < j := by exact_mod_cast (not_le.mp h)
    exact ⟨by linarith,Or.inr (by linarith)⟩

private lemma first (hn : 41 ≤ n) (hj : j ≤ 24) (hl : l ∈ Ioc (0:ℝ) (38/100))
    (hc : l ≤ cos r^2) (hb : μ ∈ Icc (1/4:ℝ) (9/10)) (hm : ChartRefine.mu n u ≤ μ) :
    Safe n u r ε ρ j ((1-node j)*μ,(1-node j)*(1-μ)+node j*l) := by
  obtain ⟨ht,ht'⟩ := knots hj
  have h₁ : 0 ≤ 1-node j := by rcases ht' with h|h <;> linarith
  have hp : 0 < 1-μ := by linarith [hb.2]
  have hl₀ := hl.1
  have hμ : 0 ≤ μ := by linarith [hb.1]
  have ha : 0 < (1-node j)*(1-μ)+node j*l := by
    rcases ht.eq_or_lt with h|h
    · simpa [← h] using hp
    · positivity
  have hn₀ : (0:ℝ) < n := by positivity
  refine ⟨⟨by dsimp; positivity,by dsimp; positivity,μ,hm,
    Or.inl ⟨l,hc,le_rfl,le_rfl⟩⟩,mul_nonneg h₁ hμ,Or.inr ?_⟩
  rcases ht' with ht'|ht'
  · left; simp [ht']
  right
  apply series (mul_nonneg h₁ hμ) ha
  linarith only [ht',mul_le_mul_of_nonneg_left hb.1 h₁,mul_le_mul_of_nonneg_left hl.2 ht]

private lemma second (hn : 41 ≤ n) (hj : j ≤ 24) (hε : 0 ≤ ε) (hr : ε ≤ G.R)
    (hR : G.R ≤ 1) (hC : A₀ n ρ (1/100) ≤ G.C) (hb : μ ∈ Icc (1/4:ℝ) (9/10))
    (hm : ChartRefine.mu n u ≤ μ) (hcut : 1/50 < μ-node j*G.R*G.C) :
    Safe n u r ε ρ j (μ-node j*G.R*G.C,1-μ+node j*G.R*(G.C/n-1/100)) := by
  obtain ⟨ht,ht'⟩ := knots hj
  have ht₁ : node j ≤ 1 := by rcases ht' with h|h <;> linarith
  have hn' : (41:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by positivity
  have hC₀ : 0 ≤ G.C := le_trans (by unfold A₀ kappa; positivity) hC
  have hR₀ := hε.trans hr
  have hw : node j*G.R ≤ 1 := (mul_le_of_le_one_right ht hR).trans ht₁
  have hx : node j*G.R*(G.C/n) ≤ (9:ℝ)/400 := by
    rw [← mul_div_assoc,div_le_iff₀ hn₀]
    linarith only [hcut,hb.2,hn']
  have ha : 0 < 1-μ+node j*G.R*(G.C/n-1/100) := by
    linarith only [hb.2,hw,show 0 ≤ node j*G.R*(G.C/n) by positivity]
  have hd : 0 ≤ μ-node j*G.R*G.C := by linarith only [hcut]
  refine ⟨⟨by dsimp; positivity,by dsimp; positivity,μ,hm,
    Or.inr ⟨G.R,G.C,1/100,hr,by norm_num,hC,le_rfl,le_rfl⟩⟩,hd,
    Or.inr (Or.inr (series hd ha ?_))⟩
  linarith only [hcut,hb.1,hx,mul_nonneg ht hR₀]

/-- Closed scalar bounds on a group, including outward displacement rounding.
No conditions on the 25 individual nodes or on the choice of `pick`. -/
theorem checks (hn : 41 ≤ n) (hs : 1-cos r^2 ∈ Icc (62/100:ℝ) G.s)
    (ht : G.top ∈ Icc (1/4:ℝ) G.s) (hs' : G.s ≤ 7/8)
    (hu : u ∈ Icc (capParameter n r) (capParameter n r+n*G.drift)) (hun : u < n)
    (hm : 1-u/n ≤ G.top) (hε : ε ∈ Icc (0:ℝ) G.R) (hC : A₀ n ρ (1/100) ≤ G.C)
    (hj : j ≤ 24) : Safe n u r ε ρ j (G.pair n u j) := by
  have hn' : (41:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hd : 0 < (n:ℝ)-1 := by linarith
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add,le_div_iff₀ hp] at hm
  have hgap : 1-cos r^2 ≤ G.top+G.drift := by
    apply le_of_mul_le_mul_left _ hp
    have h := hu.2
    unfold capParameter at h
    linarith only [h,hm]
  have hfloor : G.floor ≤ cos r^2 := by
    unfold floor
    linarith only [le_min hs.2 hgap]
  have hf : G.floor ∈ Ioc (0:ℝ) (38/100) := by
    unfold floor
    constructor
    · linarith only [hs',min_le_left G.s (G.top+G.drift)]
    · linarith only [hs.1,le_min hs.2 hgap]
  have hb : G.upper n ∈ Icc (1/4:ℝ) (9/10) := by
    rw [upper,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht.1 hp.le],
      by linarith only [hn',mul_le_mul_of_nonneg_left (ht.2.trans hs') hp.le]⟩
  have hμ : ChartRefine.mu n u ≤ G.upper n := by
    rw [ChartRefine.mu,upper,le_div_iff₀ hd]
    field_simp
    linarith only [hm]
  unfold pair
  dsimp only
  split
  · next h =>
    subst j
    have hμ' : 0 ≤ ChartRefine.mu n u := by
      rw [ChartRefine.mu,sub_nonneg,div_le_iff₀ hd]; linarith
    have ha : 0 < (u-1)/(n-1:ℝ) := by unfold ChartRefine.mu at hμ; linarith [hb.2]
    refine ⟨⟨by dsimp; positivity,by dsimp; positivity,ChartRefine.mu n u,le_rfl,
      Or.inl ⟨G.floor,hfloor,?_⟩⟩,hμ',Or.inl rfl⟩
    simp [Dominated,node,ChartRefine.mu]
  · split
    · next h => exact G.second hn hj hε.1 hε.2 h.2.1 hC hb hμ h.2.2
    · exact first hn hj hf hfloor hb hμ

theorem nodes (h : ∀ j ≤ 24, Safe n u r ε ρ j (G.pair n u j)) :
    (∀ j ≤ 24, ScalarNode (G.grid n u) n u r ε ρ j) ∧ (∀ j ≤ 24, 0 ≤ (G.grid n u).m j) :=
  ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2.1⟩

end Group

/-- A point group does not need any displacement rounding. The floor
`1-s` is the cap floor, and the radius and spectral coefficient are exact. -/
def pointGroup (n : ℕ) (r u ε ρ : ℝ) (pick : ℕ → Bool) : Group :=
  ⟨1-cos r^2,max (1/4) (1-u/n),1,ε,A₀ n ρ (1/100),pick⟩

/-- All 25 node conditions for every admissible early-chart point.
The choice of the majorant at each positive knot is unrestricted. -/
theorem allNodes (hn : 41 ≤ n) (hn' : n ≤ 45)
    (hl : 992*n ≤ 1600*((n:ℝ)-capParameter n r))
    (hb : 1600*((n:ℝ)-capParameter n r) ≤ (directEnd n:ℝ)*n)
    (hu : capParameter n r ≤ u) (hun : u < n) (he : 0 ≤ ε) (pick : ℕ → Bool) :
    let g := (pointGroup n r u ε ρ pick).grid n u
    (∀ j ≤ 24, ScalarNode g n u r ε ρ j) ∧ (∀ j ≤ 24, 0 ≤ g.m j) := by
  have hp : (0:ℝ) < n := by positivity
  have hs : 62/100 ≤ 1-cos r^2 := by
    apply le_of_mul_le_mul_left _ hp
    unfold capParameter at hl
    linarith only [hl]
  have hb' : 1-cos r^2 ≤ 7/8 := by
    have hend : (directEnd n:ℝ) ≤ 1387 := by
      interval_cases n <;> norm_num [directEnd]
    apply le_of_mul_le_mul_left _ hp
    unfold capParameter at hb
    linarith only [hb,mul_le_mul_of_nonneg_right hend hp.le,hp]
  have hm : 1-u/n ≤ 1-cos r^2 := sub_le_sub_left
    ((le_div_iff₀ hp).mpr (by unfold capParameter at hu; linarith only [hu])) _
  have hK : 0 ≤ capParameter n r := by unfold capParameter; positivity
  apply (pointGroup n r u ε ρ pick).nodes
  intro j hj
  exact (pointGroup n r u ε ρ pick).checks hn ⟨hs,le_rfl⟩
    ⟨le_max_left _ _,max_le (by dsimp [pointGroup]; linarith only [hs]) hm⟩ hb'
    ⟨hu,by dsimp [pointGroup]; linarith only [hun,hK]⟩ hun (le_max_right _ _)
    ⟨he,le_rfl⟩ le_rfl hj

end SphericalCovering.ChartEarly
