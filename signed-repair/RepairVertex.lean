module
public import RepairDual
@[expose] public section
noncomputable section
namespace SignedRepair.Box
open Finset Filter Topology SignedRepair.Finite
variable {X J : Type} [Fintype X]
variable (A : X → V J) (c h : X → ℝ) (b : V J)

def Feasible (x : X → ℝ) := push A x = b ∧ ∀ i, 0 ≤ x i ∧ x i ≤ h i

def pin (l : Price J) (i : X) := if gap A c l i < 0 then h i else 0

def Settled (l : Price J) (x : X → ℝ) := ∀ i,
  (gap A c l i < 0 → x i = h i) ∧ (0 < gap A c l i → x i = 0)

def lag (l : Price J) (x : X → ℝ) := l (b - push A x) + dot x c

def score (l : Price J) := lag A c b l (pin A c h l)

variable {A c h b}

theorem lag_diff (l : Price J) (x y : X → ℝ) :
    lag A c b l y - lag A c b l x = ∑ i, (y i - x i) * gap A c l i := by
  simp only [lag,push,dot,map_sub,map_sum,map_smul,smul_eq_mul,gap,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem lag_eq {l : Price J} {x : X → ℝ} (hx : Settled A c h l x) :
    score A c h b l = lag A c b l x := by
  apply sub_eq_zero.mp; unfold score; rw [lag_diff]; apply sum_eq_zero; intro i _
  rcases lt_trichotomy (gap A c l i) 0 with hn|he|hp
  · simp [pin,hn,(hx i).1 hn]
  · rw [he,mul_zero]
  · simp [pin,hp.not_gt,(hx i).2 hp]

omit [Fintype X] in
theorem pin_settled (l : Price J) : Settled A c h l (pin A c h l) := by
  intro i; exact ⟨fun hn => ite_eq_left hn,fun hp => ite_eq_right hp.not_gt⟩

theorem weak (l : Price J) {x : X → ℝ} (hx : Feasible A h b x) : score A c h b l ≤ dot x c := by
  have he : lag A c b l x = dot x c := by simp [lag,hx.1]
  rw [← he]; unfold score; apply sub_nonneg.mp; rw [lag_diff]; apply sum_nonneg; intro i _
  by_cases hn : gap A c l i < 0
  · rw [(pin_settled (A := A) (c := c) (h := h) l i).1 hn]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx.2 i).2) hn.le
  · simp only [pin,ite_eq_right hn,sub_zero]
    exact mul_nonneg (hx.2 i).1 (not_lt.mp hn)

theorem score_move {l d : Price J} {x : X → ℝ} {t : ℝ} (h1 : Settled A c h l x)
    (h2 : Settled A c h (l + t • d) x) :
    score A c h b (l + t • d) = score A c h b l + t * d (b - push A x) := by
  rw [lag_eq h2,lag_eq h1]; simp only [lag,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]; ring

omit [Fintype X] in
theorem gap_move (l d : Price J) (i : X) (t : ℝ) :
    gap A c (l + t • d) i = gap A c l i - t * d (A i) := by
  simp only [gap,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]; ring

theorem stable_div (a r t : ℝ) (ht : 0 ≤ t) (he : 0 < a/r → t ≤ a/r) :
    (a-r*t < 0 → a ≤ 0) ∧ (0 < a-r*t → 0 ≤ a) := by
  constructor
  · intro h; by_contra! h'
    have hr : 0 < r := by by_contra! h''; linarith [mul_nonpos_of_nonpos_of_nonneg h'' ht]
    have hx := (le_div_iff₀ hr).mp (he (div_pos h' hr)); linarith
  · intro h; by_contra! h'
    have hr : r < 0 := by by_contra! h''; linarith [mul_nonneg h'' ht]
    have hx := (le_div_iff_of_neg hr).mp (he (div_pos_of_neg_of_neg h' hr)); linarith

/-- No strict sign can reverse before the next hyperplane. -/
theorem stable {l d : Price J} {x : X → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ i, 0 < gap A c l i / d (A i) → t ≤ gap A c l i / d (A i))
    (h1 : Settled A c h l x)
    (hz : ∀ i ∈ ties A c l, (0 < d (A i) → x i = h i) ∧ (d (A i) < 0 → x i = 0)) :
    Settled A c h (l + t • d) x := by
  intro i; rw [gap_move,mul_comm t]
  have hh := stable_div _ _ _ ht (he i)
  by_cases hi : i ∈ ties A c l
  · rw [mem_ties.mp hi]
    constructor
    · intro hn; apply (hz i hi).1; by_contra! h'; linarith [mul_nonpos_of_nonpos_of_nonneg h' ht]
    · intro hp; apply (hz i hi).2; by_contra! h'; linarith [mul_nonneg h' ht]
  · have hn : gap A c l i ≠ 0 := mt mem_ties.mpr hi
    exact ⟨fun hm => (h1 i).1 ((hh.1 hm).lt_of_ne hn),fun hp => (h1 i).2 ((hh.2 hp).lt_of_ne hn.symm)⟩

/-- Walk to the first new tie. A strictly improving ray without a tie
    contradicts the feasible primal bound. -/
theorem walk {l d : Price J} {x : X → ℝ} (hx : Feasible A h b x)
    (hz : ∀ i ∈ ties A c l, d (A i) = 0)
    (hd : 0 < d (b - push A (pin A c h l)) ∨
       (0 ≤ d (b - push A (pin A c h l)) ∧ ∃ i, 0 < gap A c l i / d (A i))) :
    ∃ r, score A c h b l ≤ score A c h b r ∧ ties A c l ⊂ ties A c r := by
  classical
  let ratio (i : X) := gap A c l i / d (A i)
  let S := univ.filter fun i => 0 < ratio i
  have he (t : ℝ) (ht : 0 ≤ t) (h' : ∀ i, 0 < ratio i → t ≤ ratio i) :
      score A c h b (l + t • d) = score A c h b l + t * d (b - push A (pin A c h l)) :=
    score_move (pin_settled _) (stable ht h' (pin_settled _) (fun i hi => by simp [hz i hi]))
  have hne : S.Nonempty := by
    by_contra hs
    have hn (i) : ¬ 0 < ratio i := fun hi => hs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hpos := hd.resolve_right fun hr => hr.2.elim fun i hi => hn i hi
    let t := (dot x c - score A c h b l + 1) / d (b - push A (pin A c h l))
    have ht : 0 ≤ t := div_nonneg (by linarith [weak (c := c) l hx]) hpos.le
    have hh := weak (c := c) (l + t • d) hx
    rw [he t ht (fun i hi => (hn i hi).elim)] at hh
    unfold t at hh; rw [div_mul_cancel₀ _ hpos.ne'] at hh; linarith
  obtain ⟨i,hi,hm⟩ := exists_min_image S ratio hne
  have hp := (mem_filter.mp hi).2
  refine ⟨l + ratio i • d,?_,?_,?_⟩
  · rw [he _ hp.le (fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (hd.elim (·.le) And.left))
  · intro j hj; rw [mem_ties,gap_move,hz j hj,mul_zero,sub_zero]; exact mem_ties.mp hj
  · intro h'; have hn : d (A i) ≠ 0 := by intro h0; simp [ratio,h0] at hp
    have hi' : i ∈ ties A c (l + ratio i • d) := by
      rw [mem_ties,gap_move]; unfold ratio; rw [div_mul_cancel₀ _ hn,sub_self]
    exact hn (hz i (h' hi'))

theorem climb (ha : Full A) {x : X → ℝ} (hx : Feasible A h b x) (l : Price J) :
    ∃ v : Vertex A c, score A c h b l ≤ score A c h b v.val := by
  classical
  by_cases hl : Spanning A c l
  · exact ⟨⟨l,hl⟩,le_rfl⟩
  obtain ⟨d,hd,hz⟩ := missing hl
  have hz' : ∀ i ∈ ties A c l, (-d) (A i) = 0 := fun i hi => by simp [hz i hi]
  have hh : ∃ r, score A c h b l ≤ score A c h b r ∧ ties A c l ⊂ ties A c r := by
    rcases lt_trichotomy 0 (d (b - push A (pin A c h l))) with hp|he|hn
    · exact walk hx hz (.inl hp)
    · obtain ⟨i,hi⟩ := not_forall.mp (mt (ha d) hd)
      have hg : gap A c l i ≠ 0 := fun h0 => hi (hz i (mem_ties.mpr h0))
      rcases lt_or_gt_of_ne (div_ne_zero hg hi) with hneg|hpos
      · exact walk hx hz' (.inr ⟨by simp [← he],i,by simpa [div_neg] using neg_pos.mpr hneg⟩)
      · exact walk hx hz (.inr ⟨he.le,i,hpos⟩)
    · exact walk hx hz' (.inl (by simpa using neg_pos.mpr hn))
  obtain ⟨r,hr,hgt⟩ := hh
  obtain ⟨v,hv⟩ := climb ha hx r
  exact ⟨v,hr.trans hv⟩
termination_by Fintype.card X - (ties A c l).card
decreasing_by have := card_lt_card hgt; have := card_le_univ (ties A c r); omega

/-- The entire dual maximum is attained on a list independent of b and h. -/
theorem maximizer [Fintype (Vertex A c)] (ha : Full A) {x : X → ℝ} (hx : Feasible A h b x) :
    ∃ v : Vertex A c, ∀ l, score A c h b l ≤ score A c h b v.val := by
  obtain ⟨v0,_⟩ := climb (c := c) ha hx 0
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun r : Vertex A c => score A c h b r.val) ⟨v0,mem_univ _⟩
  refine ⟨v,fun l => ?_⟩
  obtain ⟨r,hr⟩ := climb (c := c) ha hx l
  exact hr.trans (hv r (mem_univ r))
end SignedRepair.Box
