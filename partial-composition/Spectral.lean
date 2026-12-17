module
public import SignedWitness
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
namespace PartialComposition.Spectral
open Finset
open scoped Classical InnerProductSpace
noncomputable section
variable {Ω I : Type} [Fintype Ω] {r a b k : ℕ}
abbrev V (Ω : Type) := Ω → ℝ
abbrev Op (Ω : Type) := V Ω →ₗ[ℝ] V Ω

def dot (p q : V Ω) := ∑ i,p i*q i

theorem sym (p q : V Ω) : dot p q=dot q p := by unfold dot; simp only [mul_comm]

theorem pos (p : V Ω) : 0 ≤ dot p p := sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_eq (p q : V Ω) : ⟪WithLp.toLp 2 p,WithLp.toLp 2 q⟫_ℝ=dot p q := by
  simp [PiLp.inner_apply,dot,mul_comm]

structure Projection (S : Submodule ℝ (V Ω)) where
  op : Op Ω
  mem : ∀ p,op p ∈ S
  fix : ∀ p ∈ S,op p=p
  adj : ∀ p q,dot (op p) q=dot p (op q)

def proj (S : Submodule ℝ (V Ω)) : Projection S := by
  let e := (WithLp.linearEquiv 2 ℝ (V Ω)).symm
  let T : Submodule ℝ (EuclideanSpace ℝ Ω) := S.map e.toLinearMap
  let L : Op Ω := e.symm.toLinearMap.comp (T.starProjection.toLinearMap.comp e.toLinearMap)
  refine ⟨L,fun p => ?_,fun p hp => ?_,fun p q => ?_⟩
  · have h : T.starProjection (e p) ∈ T := (T.orthogonalProjectionOnto (e p)).property
    obtain ⟨u,g,b⟩ := (Submodule.mem_map.mp h)
    change e u = T.starProjection (e p) at b
    change e.symm (T.starProjection (e p)) ∈ S; rw [← b,e.symm_apply_apply]; exact g
  · have h : e p ∈ T := Submodule.mem_map.mpr ⟨p,hp,rfl⟩
    change e.symm (T.starProjection (e p))=p; rw [Submodule.starProjection_eq_self_iff.mpr h,e.symm_apply_apply]
  · rw [← dot_eq,← dot_eq]; exact T.starProjection_isSymmetric (e p) (e q)

def product (p : V Ω) : Op Ω where
  toFun q z := p z*q z
  map_add' q r := by ext; simp [mul_add]
  map_smul' c q := by ext; simp [mul_left_comm]

def filtration (x : I → Ω → ℝ) (v : V Ω) (r j : ℕ) : Submodule ℝ (V Ω) :=
  if r<j then ⊤ else if j=0 then ⊥ else (space x (j-1)).map (product v)

variable (x : I → Ω → ℝ) (v : V Ω) (r : ℕ)

def P (i : ℕ) := proj (filtration x v r i)

def layer (i : ℕ) := (P x v r (i+1)).op-(P x v r i).op

def A : Op Ω := ∑ i ∈ range (r+1),((r-i:ℕ):ℝ) • layer x v r i

omit [Fintype Ω] in
theorem level (i : ℕ) (h : i<r) (p : V Ω) : p ∈ filtration x v r (i+1) ↔
    ∃ f,Deg x i f ∧ ∀ z,v z*f z=p z := by
  rw [filtration,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,Submodule.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => funext_iff

omit [Fintype Ω] in
theorem grows {i j : ℕ} (h : i≤j) : filtration x v r i ≤ filtration x v r j := by
  by_cases t : r<j
  · simp [filtration,t]
  cases i with
  | zero => simp [filtration]
  | succ i =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    intro p hp; rw [level _ _ _ _ (by omega)] at hp ⊢
    obtain ⟨f,d,g⟩ := hp; exact ⟨f,d.mono (by omega),g⟩

theorem layer_mem (i : ℕ) (p : V Ω) : layer x v r i p ∈ filtration x v r (i+1) :=
  (filtration ..).sub_mem ((P ..).mem p) (grows x v r (Nat.le_succ i) ((P ..).mem p))

theorem layer_adj (i : ℕ) (p q : V Ω) : dot (layer x v r i p) q=dot p (layer x v r i q) := by
  have l := (P x v r i).adj p q; have h := (P x v r (i+1)).adj p q
  simp only [dot,layer,LinearMap.sub_apply,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib] at *; rw [l,h]

theorem layer_kill (i : ℕ) {p : V Ω} (h : p ∈ filtration x v r i) : layer x v r i p=0 := by
  rw [layer,LinearMap.sub_apply,(P ..).fix _ h,(P ..).fix _ (grows x v r (Nat.le_succ i) h),sub_self]

theorem band_right {i j : ℕ} (l : j≤r) {f : V Ω} (d : Deg x k f) (b : i+k<j) (p q : V Ω) :
    ∑ z,layer x v r i p z*layer x v r j q z*f z=0 := by
  obtain ⟨g,e,a⟩ := (level x v r i (by omega) _).mp (layer_mem x v r i p)
  let t := fun z => layer x v r i p z*f z
  have m : t ∈ filtration x v r j := by
    apply grows x v r (show i+k+1≤j by omega)
    rw [level _ _ _ _ (by omega)]; exact ⟨_,e.mul d,fun z => by dsimp only [t]; rw [← a]; ring⟩
  have u := layer_adj x v r j t q; rw [layer_kill x v r j m] at u
  rw [show (∑ z,layer x v r i p z*layer x v r j q z*f z) = dot t (layer x v r j q) by
    unfold dot t; apply sum_congr rfl; intros; ring,← u]; simp [dot]

theorem band {i j : ℕ} (l : i≤r) (h : j≤r) {f : V Ω} (d : Deg x k f) (b : i+k<j ∨ j+k < i) (p q : V Ω) :
    ∑ z,layer x v r i p z*layer x v r j q z*f z=0 := by
  rcases b with b|b
  · exact band_right x v r h d b p q
  · simpa only [mul_comm (layer x v r j q _) (layer x v r i p _)] using band_right x v r l d b q p

theorem orth {i j : ℕ} (l : i≤r) (h : j≤r) (b : i≠j) (p q : V Ω) :
    dot (layer x v r i p) (layer x v r j q)=0 := by
  simpa only [dot,mul_one] using band x v r l h (Deg.const 1) (by omega) p q

theorem resolve (p : V Ω) (z : Ω) : ∑ i ∈ range (r+1),layer x v r i p z=p z := by
  have e : (P x v r 0).op p=0 := by
    have h := (P x v r 0).mem p; simpa [filtration] using h
  have g := (P x v r (r+1)).fix p (by simp [filtration])
  have t := sum_range_sub (fun i => (P x v r i).op p z) (r+1)
  simpa only [g,e,Pi.zero_apply,sub_zero,layer,LinearMap.sub_apply,Pi.sub_apply] using t

theorem component {i : ℕ} (l : i≤r) (p q : V Ω) :
    dot (layer x v r i p) q=dot (layer x v r i p) (layer x v r i q) := by
  calc
    _ = ∑ j ∈ range (r+1),dot (layer x v r i p) (layer x v r j q) := by
      unfold dot; rw [sum_comm (s:=range (r+1))]; simp only [← mul_sum,resolve]
    _ = _ := sum_eq_single i (fun j h b => orth x v r l (by simp at h; omega) (Ne.symm b) p q)
      (fun h => (h (mem_range.mpr (by omega))).elim)

def bilin : V Ω →ₗ[ℝ] V Ω →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun p q => dot (A x v r p) q)
  (by intros; simp [dot,add_mul,sum_add_distrib])
  (by intros; simp [dot,mul_assoc,mul_sum])
  (by intros; simp [dot,mul_add,sum_add_distrib])
  (by intros; simp [dot,mul_left_comm,mul_sum])

theorem expand (p q : V Ω) : bilin x v r p q =
    ∑ i ∈ range (r+1),((r-i:ℕ):ℝ)*dot (layer x v r i p) q := by
  simp only [bilin,LinearMap.mk₂_apply,dot,A,LinearMap.sum_apply,Finset.sum_apply,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem symmetric (p q : V Ω) : bilin x v r p q=bilin x v r q p := by
  rw [expand,expand]; apply sum_congr rfl; intro i _; rw [layer_adj,sym p]

theorem positive (p : V Ω) : 0≤bilin x v r p p := by
  rw [expand]; apply sum_nonneg; intro i h
  rw [component x v r (i:=i) (by simp at h; omega)]; exact mul_nonneg (by positivity) (pos _)

theorem upper (p : V Ω) : bilin x v r p p ≤ r*∑ z,(p z)^2 := by
  rw [expand]
  calc
    _ ≤ ∑ i ∈ range (r+1),(r:ℝ)*dot (layer x v r i p) p := by
      apply sum_le_sum; intro i h; apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le r i)
      rw [component x v r (i:=i) (by simp at h; omega)]; exact pos _
    _ = _ := by rw [← mul_sum]; unfold dot; rw [sum_comm]; simp only [← sum_mul,resolve,sq]

theorem top (pr : 0<r) (p : V Ω) : bilin x v r v p = r*dot v p := by
  have a : v ∈ filtration x v r 1 := by
    rw [level x v r 0 pr]; exact ⟨_,Deg.const 1,by simp⟩
  have b : (P x v r 0).op v=0 := by
    have t := (P x v r 0).mem v; simpa [filtration] using t
  rw [expand,sum_eq_single 0]
  · rw [layer,LinearMap.sub_apply,(P ..).fix _ a,b]; simp
  · intro i _ h; rw [layer_kill x v r i (grows x v r (by omega : 1 ≤ i) a)]; simp [dot]
  · simp

theorem kernel (w : V Ω) (h : ∀ p,Deg x (r-1) p → ∑ z,v z*w z*p z=0) (q : V Ω) :
    bilin x v r w q=0 := by
  rw [expand]; apply sum_eq_zero; intro i l; simp only [mem_range] at l
  by_cases a : i<r
  · rw [layer_adj]
    obtain ⟨p,t,e⟩ := (level x v r i a _).mp (layer_mem x v r i q)
    have b : dot w (layer x v r i q) = ∑ z,v z*w z*p z := by
      apply sum_congr rfl; intro z _; rw [← e]; ring
    rw [b,h _ (t.mono (by omega)),mul_zero]
  · simp [show r-i=0 by omega]

def Supported (g : Promise Ω) (b : Bool) (p : V Ω) := ∀ z,g z≠some b → p z=0

omit [Fintype Ω] in
theorem kept (g : Promise Ω) (b : Bool) (ψ : V Ω) :
    Supported g b (fun z => keep (sgn b*label g z) (sgn b*ψ z) (v z)) := by
  intro z t; dsimp only; unfold keep; split
  · rename_i h
    have a := h.1; unfold label at a
    cases q : g z with
    | none => simp [q] at a
    | some w => cases b <;> cases w <;> simp [q,sgn] at t a <;> linarith
  · rfl

variable [Fintype I]
theorem coupled (B : Bits I Ω) (g : Promise Ω) (pr : 0<r) (h : 3^12*(r-1)<degree B g) :
    ∃ v p q : V Ω,Supported g true p ∧ Supported g false q ∧
      5*r/32 ≤ bilin B.coord v r p q ∧ dot p p+dot q q ≤ 9/8 := by
  obtain ⟨μ,ψ,a,m,b,l,t⟩ := Witness.signed B g h
  let u := fun z => Real.sqrt |ψ z|
  let w := fun z => if 0≤ψ z then u z else -u z
  have e (z : Ω) : u z^2=|ψ z| := Real.sq_sqrt (abs_nonneg _)
  have f (z : Ω) : w z^2=|ψ z| := by unfold w; split <;> simp [e]
  have j (z : Ω) : u z*w z=ψ z := by
    unfold w; split
    · rename_i p; rw [← sq,e,abs_of_nonneg p]
    · rename_i p; rw [mul_neg,← sq,e,abs_of_neg (lt_of_not_ge p),neg_neg]
  have k := compression (label g) μ ψ u w r (by positivity) a m
    (fun z => by rcases signs g z with q|q; exact .inl ⟨q,b z q⟩; exact .inr q)
    l e f j (bilin B.coord u r) (symmetric _ _ _) (positive _ _ _) (upper _ _ _) (top _ _ _ pr)
    (kernel _ _ _ w (by intro p hp; simp only [j]; exact t p hp))
  refine ⟨u,_,_,kept u g true ψ,kept u g false ψ,?_⟩
  simpa only [dot,sgn,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,sq] using k

#print axioms coupled
#print axioms upper
#print axioms band
end
end PartialComposition.Spectral
