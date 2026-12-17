module
public import RepairVertex
@[expose] public section
noncomputable section
namespace SignedRepair.Box
open Finset Filter Topology SignedRepair.Finite Module
open scoped Classical
variable {X J : Type} [Fintype X] {A : X → V J} {c h : X → ℝ} {b : V J}

/-- One-sided derivative test at any maximizing price. -/
theorem slope {l : Price J} (hl : ∀ r, score A c h b r ≤ score A c h b l)
    (d : Price J) {x : X → ℝ} (hx : Settled A c h l x)
    (hz : ∀ i ∈ ties A c l, (0 < d (A i) → x i = h i) ∧ (d (A i) < 0 → x i = 0)) :
    d (b - push A x) ≤ 0 := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < gap A c l i / d (A i) → t ≤ gap A c l i / d (A i) := by
    apply eventually_all.mpr; intro i
    by_cases hp : 0 < gap A c l i / d (A i)
    · exact (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 (gap A c l i / d (A i)) from Ioc_mem_nhdsGT hp).mono
        fun _ ht _ => ht.2
    · exact Eventually.of_forall fun _ hh => (hp hh).elim
  obtain ⟨t,ht,h'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and he).exists
  have hh := hl (l + t • d)
  rw [score_move hx (stable ht.le h' hx hz)] at hh
  by_contra! hp; linarith [mul_pos ht hp]

variable (g : Generic A c) (l : Vertex A c)

theorem coord_on (i j : ties A c l.val) :
    (basis g l).coord i (A j) = if j = i then 1 else 0 := by
  rw [← basis_apply g l j,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

/-- Dual perturbations supported on a single tied column prove both
    box inequalities for its residual coefficient. -/
theorem coord_bounds (hl : ∀ r, score A c h b r ≤ score A c h b l.val) (i : ties A c l.val) :
    0 ≤ (basis g l).coord i (b - push A (pin A c h l.val)) ∧
    (basis g l).coord i (b - push A (pin A c h l.val)) ≤ h i := by
  classical
  let d := (basis g l).coord i
  let x := pin A c h l.val
  have ht (j : X) (hj : j ∈ ties A c l.val) : x j = 0 := by simp [x,pin,mem_ties.mp hj]
  constructor
  · have he := slope hl (-d) (pin_settled _) (by
      intro j hj
      have hc : d (A j) = if (⟨j,hj⟩ : ties A c l.val) = i then 1 else 0 := coord_on g l i ⟨j,hj⟩
      rw [LinearMap.neg_apply,hc,show pin A c h l.val j = 0 from ht j hj]; split <;> norm_num)
    simpa [d] using he
  · let y (j) := x j + if i.val = j then h i else 0
    have hy : Settled A c h l.val y := by
      intro j
      by_cases hj : i.val = j
      · subst j; simp [mem_ties.mp i.property]
      · simpa only [y,ite_eq_right hj,add_zero,x] using pin_settled (A := A) (c := c) (h := h) l.val j
    have he := slope hl d hy (by
      intro j hj
      have hc : d (A j) = if (⟨j,hj⟩ : ties A c l.val) = i then 1 else 0 := coord_on g l i ⟨j,hj⟩
      rw [hc]; split
      next h' => have hji : j = i.val := congrArg Subtype.val h'; subst j; simp [y,ht _ i.property]
      next => simp)
    have eh : push A y = push A x + h i • A i := by
      simp [push,y,add_smul,sum_add_distrib,ite_smul]
    have hi : d (A i) = 1 := by simpa [d] using coord_on g l i i
    rw [eh,← sub_sub,map_sub,map_smul,smul_eq_mul,hi,mul_one] at he
    exact sub_nonpos.mp he

/-- Closed form solution: saturation off the ties and basis coordinates
    on them. Both the box and the target moment vector may vary. -/
def solve (h : X → ℝ) (b : V J) (i : X) :=
  if hi : i ∈ ties A c l.val then
    (basis g l).coord ⟨i,hi⟩ (b - push A (pin A c h l.val))
  else pin A c h l.val i

theorem solve_settled : Settled A c h l.val (solve g l h b) := by
  intro i; by_cases hi : i ∈ ties A c l.val
  · simp [mem_ties.mp hi]
  · simpa only [solve,dite_eq_right hi] using pin_settled (A := A) (c := c) (h := h) l.val i

theorem solve_push : push A (solve g l h b) = b := by
  let x := pin A c h l.val
  suffices he : push A (solve g l h b - x) = b - push A x by
    rw [push_sub,sub_eq_sub_iff_add_eq_add,add_left_inj] at he; exact he
  unfold push at *
  rw [sum_on (S := ties A c l.val) (by intro i hi; simp [solve,hi,x])]
  refine Eq.trans ?_ ((basis g l).sum_repr (b - push A x))
  apply sum_congr rfl; intro i _
  have hx : x i = 0 := by simp [x,pin,mem_ties.mp i.property]
  rw [Pi.sub_apply,hx,sub_zero,basis_apply]
  simp only [solve,dite_eq_left i.property,Basis.coord_apply,x,push]

theorem solve_feasible (hh : ∀ i, 0 ≤ h i) (hl : ∀ r, score A c h b r ≤ score A c h b l.val) :
    Feasible A h b (solve g l h b) := by
  refine ⟨solve_push g l,fun i => ?_⟩
  by_cases hi : i ∈ ties A c l.val
  · simpa only [solve,dite_eq_left hi] using coord_bounds g l hl ⟨i,hi⟩
  · simp only [solve,dite_eq_right hi,pin]; split <;> simp [hh i]

theorem solve_linear : ∃ f : ((X → ℝ) × V J) →ₗ[ℝ] (X → ℝ), ∀ h b, f (h,b) = solve g l h b := by
  have ha (x y : X → ℝ) : pin A c (x+y) l.val = pin A c x l.val + pin A c y l.val := by
    funext i; simp only [pin,Pi.add_apply]; split <;> simp
  have hs (t : ℝ) (x : X → ℝ) : pin A c (t • x) l.val = t • pin A c x l.val := by
    funext i; simp only [pin,Pi.smul_apply]; split <;> simp
  refine ⟨{ toFun := fun p => solve g l p.1 p.2, map_add' := ?_, map_smul' := ?_ },fun _ _ => rfl⟩
  · intro p q; funext i
    simp only [Prod.fst_add,Prod.snd_add,solve,ha,push_add,Pi.add_apply]
    split
    · rw [add_sub_add_comm,map_add]
    · rfl
  · intro t p; funext i
    simp only [Prod.smul_fst,Prod.smul_snd,solve,hs,push_scale,Pi.smul_apply,RingHom.id_apply]
    split
    · rw [← smul_sub,map_smul]
    · rfl

theorem exact_price {x : X → ℝ} (hx : Feasible A h b x) (hs : Settled A c h l.val x) :
    score A c h b l.val = dot x c := by rw [lag_eq hs]; simp [lag,hx.1]

include g in
/-- Equality in weak duality forces saturation outside the tie basis. -/
theorem unique {x y : X → ℝ} (hx : Feasible A h b x) (hs : Settled A c h l.val x)
    (hy : Feasible A h b y) (he : dot y c ≤ dot x c) : y = x := by
  have heq : dot y c = dot x c := le_antisymm he ((exact_price l hx hs).symm.le.trans (weak l.val hy))
  have hsum : ∑ i, (y i - x i) * gap A c l.val i = 0 := by
    rw [← lag_diff (b := b)]; simp [lag,hx.1,hy.1,heq]
  have hn (i) (_ : i ∈ (univ : Finset X)) : 0 ≤ (y i - x i) * gap A c l.val i := by
    rcases lt_trichotomy (gap A c l.val i) 0 with h'|h'|h'
    · rw [(hs i).1 h']; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hy.2 i).2) h'.le
    · rw [h',mul_zero]
    · rw [(hs i).2 h',sub_zero]; exact mul_nonneg (hy.2 i).1 h'.le
  have hz (i) (hi : i ∉ ties A c l.val) : (y-x) i = 0 :=
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hsum i (mem_univ _))).resolve_right (mt mem_ties.mpr hi)
  have hp : push A (y-x) = 0 := by rw [push_sub,hx.1,hy.1,sub_self]
  unfold push at hp
  rw [sum_on (S := ties A c l.val) (by intro i hi; rw [hz i hi,zero_smul])] at hp
  apply sub_eq_zero.mp; funext i; by_cases hi : i ∈ ties A c l.val
  · exact Fintype.linearIndependent_iff.mp (g l.val) (fun j => (y-x) j.val) hp ⟨i,hi⟩
  · exact hz i hi
end SignedRepair.Box
