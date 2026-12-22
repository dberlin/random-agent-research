module
public import SparseTransfer
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Secret
open scoped Classical
noncomputable section
variable {I Ω : Type} {d D : ℕ} {ε : ℝ}

/-! Approximate degree without the global bound (Section 7 of the paper).
`udeg B f ε` is the least degree of a polynomial within `ε` of `f` on `dom f`,
with no condition elsewhere; `udeg B f 0` is exact degree on the promise. -/

def Close (B : Bits I Ω) (f : Promise Ω) (ε : ℝ) (d : ℕ) (p : Ω → ℝ) :=
  Deg B.coord d p ∧ ∀ z w,f z=some w → |p z-sgn w|≤ε

def udeg (B : Bits I Ω) (f : Promise Ω) (ε : ℝ) : ℕ := sInf {d | ∃ p,Close B f ε d p}

theorem udeg_le {B : Bits I Ω} {f : Promise Ω} {p : Ω → ℝ} (h : Close B f ε d p) : udeg B f ε≤d :=
  Nat.sInf_le ⟨p,h⟩

theorem close_label [Fintype I] [Fintype Ω] (B : Bits I Ω) (f : Promise Ω) (e : 0≤ε) :
    Close B f ε (Fintype.card I) (label f) :=
  ⟨exactDegree B _,fun z w h => by simp [label,h,e]⟩

theorem udeg_spec [Fintype I] [Fintype Ω] (B : Bits I Ω) (f : Promise Ω) (e : 0≤ε) :
    ∃ p,Close B f ε (udeg B f ε) p :=
  Nat.sInf_mem (s:={d | ∃ p,Close B f ε d p}) ⟨_,_,close_label B f e⟩

theorem _root_.PartialComposition.Deg.zero_const {x : I → Ω → ℝ} {p : Ω → ℝ} (h : Deg x 0 p) : ∃ c,∀ z,p z=c := by
  have k := h.by_var (x:=x) (fun j f => j<1 → ∃ c,∀ z,f z=c) (fun c _ => ⟨c,by simp⟩)
    (fun u v l => by obtain ⟨s,y⟩ := u l; obtain ⟨b,w⟩ := v l; exact ⟨s+b,by simp [y,w]⟩)
    (fun _ _ l => by omega) (fun u t l => u (by omega))
  exact k (by omega)

/-- Both outputs occur on the promise. -/
def Nonconstant (f : Promise Ω) := ∀ b,∃ z,f z=some b

theorem udeg_pos [Fintype I] [Fintype Ω] {B : Bits I Ω} {f : Promise Ω} (n : Nonconstant f)
    (e : 0≤ε) (l : ε<1) : 0<udeg B f ε := by
  by_contra! h
  obtain ⟨p,t,u⟩ := udeg_spec B f e
  rw [show udeg B f ε=0 by omega] at t
  obtain ⟨c,k⟩ := Deg.zero_const t
  obtain ⟨a,ha⟩ := n true; obtain ⟨b,hb⟩ := n false
  have r := abs_le.mp (u a true ha); have s := abs_le.mp (u b false hb)
  simp only [k,sgn,ite_true,Bool.false_eq_true,ite_false] at r s; linarith


section Duality
variable [Fintype Ω]

theorem expand_functional (L : (Ω → ℝ) →L[ℝ] ℝ) (q : Ω → ℝ) : L q=∑ z,q z*L (Pi.single z 1) := by
  have e : (∑ z,q z • Pi.single z (1:ℝ))=q := by
    funext t; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e]
  simp [map_sum,map_smul]

/-- Restriction to the promise, as a linear map. -/
def restrict (f : Promise Ω) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun p z := if label f z=0 then 0 else p z
  map_add' p q := by funext z; simp only [Pi.add_apply]; split <;> simp
  map_smul' c p := by funext z; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; split <;> simp

omit [Fintype Ω] in
theorem label_ne {f : Promise Ω} {z : Ω} {w : Bool} (h : f z=some w) : label f z=sgn w ∧ label f z≠0 := by
  simp only [label,h,Option.elim_some]; exact ⟨trivial,by cases w <;> norm_num [sgn]⟩

omit [Fintype Ω] in
theorem label_some {f : Promise Ω} {z : Ω} (h : label f z≠0) : ∃ w,f z=some w := by
  unfold label at h; cases e : f z with
  | none => simp [e] at h
  | some w => exact ⟨w,rfl⟩

/-- Linear programming duality for approximation on the promise, with the strict
inequality obtained from strong separation of a compact box and a closed subspace. -/
theorem dual {x : I → Ω → ℝ} (f : Promise Ω) (e : 0≤ε)
    (h : ∀ p,Deg x d p → ¬ ∀ z w,f z=some w → |p z-sgn w|≤ε) :
    ∃ ψ : Ω → ℝ,(∀ z,label f z=0 → ψ z=0) ∧ (∀ p,Deg x d p → ∑ z,ψ z*p z=0) ∧
      ε*∑ z,|ψ z| < ∑ z,ψ z*label f z := by
  let R := restrict f
  let W := (space x d).map R
  let c := fun z => if label f z=0 then (0:ℝ) else ε
  let s := Set.pi Set.univ (fun z => Set.Icc (-c z) (c z))
  let t := {q : Ω → ℝ | q+label f ∈ W}
  have sc : IsCompact s := isCompact_univ_pi fun z => isCompact_Icc
  have sv : Convex ℝ s := convex_pi fun z _ => convex_Icc _ _
  have tc : IsClosed t :=
    (Submodule.isClosed_of_finiteDimensional W).preimage (continuous_id.add continuous_const)
  have tv : Convex ℝ t := by
    intro q hq r hr a b ha hb hab
    have k : a • q+b • r+label f=a • (q+label f)+b • (r+label f) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
    change _ ∈ W; rw [k]; exact W.add_mem (W.smul_mem _ hq) (W.smul_mem _ hr)
  have dj : Disjoint s t := by
    rw [Set.disjoint_left]; intro q hq ht
    obtain ⟨p,hp,k⟩ := Submodule.mem_map.mp ht
    apply h p hp; intro z w hz
    obtain ⟨l,nz⟩ := label_ne hz
    have m := congrFun k z
    simp only [R,restrict,LinearMap.coe_mk,AddHom.coe_mk,nz,ite_false,Pi.add_apply] at m
    have hq' := hq z (Set.mem_univ _)
    simp only [c,nz,ite_false,Set.mem_Icc] at hq'
    rw [m,← l,add_sub_cancel_right,abs_le]; exact hq'
  obtain ⟨L,u,v,a,uv,b⟩ := geometric_hahn_banach_compact_closed sv sc tv tc dj
  have zero (w : Ω → ℝ) (hw : w ∈ W) : L w=0 := by
    by_contra r
    have k := b ((((v+L (label f))/L w) • w)-label f) (by
      change _ ∈ W; rw [sub_add_cancel]; exact W.smul_mem _ hw)
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ r] at k; linarith
  have top := b (-label f) (by change _ ∈ W; rw [neg_add_cancel]; exact W.zero_mem)
  rw [map_neg] at top
  let ψ := fun z => if label f z=0 then (0:ℝ) else -L (Pi.single z 1)
  have val (q : Ω → ℝ) : ∑ z,ψ z*q z= -L (R q) := by
    rw [expand_functional L (R q),← sum_neg_distrib]; apply sum_congr rfl; intro z _
    simp only [ψ,R,restrict,LinearMap.coe_mk,AddHom.coe_mk]; split <;> ring
  have fix : R (label f)=label f := by
    funext z; simp only [R,restrict,LinearMap.coe_mk,AddHom.coe_mk]; split <;> simp_all
  refine ⟨ψ,fun z k => by simp [ψ,k],fun p hp => ?_,?_⟩
  · rw [val,zero _ (Submodule.mem_map_of_mem hp),neg_zero]
  let E := fun z => if label f z=0 then (0:ℝ) else ε*(if 0≤L (Pi.single z 1) then 1 else -1)
  have Es : E ∈ s := by
    intro z _; simp only [E,c,Set.mem_Icc]; split
    · simp
    · split <;> constructor <;> linarith
  have LE : L E=ε*∑ z,|ψ z| := by
    rw [expand_functional,mul_sum]; apply sum_congr rfl; intro z _
    simp only [E,ψ]; split
    · simp
    · split
      · rename_i h; rw [abs_neg,abs_of_nonneg h]; ring
      · rename_i h; rw [abs_neg,abs_of_neg (not_le.mp h)]; ring
  have k := a E Es
  rw [val,fix]; linarith

theorem no_close_of_dual {x : I → Ω → ℝ} {f : Promise Ω} {ψ : Ω → ℝ}
    (s : ∀ z,label f z=0 → ψ z=0) (o : ∀ p,Deg x d p → ∑ z,ψ z*p z=0)
    (c : ε*∑ z,|ψ z| < ∑ z,ψ z*label f z) (p : Ω → ℝ) (hp : Deg x d p) :
    ¬ ∀ z w,f z=some w → |p z-sgn w|≤ε := by
  intro h
  have k : ∑ z,ψ z*label f z ≤ ε*∑ z,|ψ z| := by
    have m : ∑ z,ψ z*label f z=∑ z,ψ z*(label f z-p z) := by
      simp only [mul_sub,sum_sub_distrib,o p hp,sub_zero]
    rw [m,mul_sum]; apply sum_le_sum; intro z _
    by_cases l : label f z=0
    · simp [s z l]
    obtain ⟨w,hw⟩ := label_some l
    have a := h z w hw; rw [← (label_ne hw).1,abs_sub_comm] at a
    calc
      _ ≤ |ψ z*(label f z-p z)| := le_abs_self _
      _ = abs (ψ z)*abs (label f z-p z) := abs_mul ..
      _ ≤ abs (ψ z)*ε := mul_le_mul_of_nonneg_left a (abs_nonneg _)
      _ = _ := mul_comm ..
  linarith

theorem dual_of_lt [Fintype I] (B : Bits I Ω) (f : Promise Ω) (e : 0≤ε) (h : d<udeg B f ε) :
    ∃ ψ : Ω → ℝ,(∀ z,label f z=0 → ψ z=0) ∧ (∀ p,Deg B.coord d p → ∑ z,ψ z*p z=0) ∧
      ε*∑ z,|ψ z| < ∑ z,ψ z*label f z :=
  dual f e fun _ hp k => h.not_ge (udeg_le ⟨hp,k⟩)

theorem lt_of_dual [Fintype I] (B : Bits I Ω) {f : Promise Ω} {ψ : Ω → ℝ} (e : 0≤ε)
    (s : ∀ z,label f z=0 → ψ z=0) (o : ∀ p,Deg B.coord d p → ∑ z,ψ z*p z=0)
    (c : ε*∑ z,|ψ z| < ∑ z,ψ z*label f z) : d<udeg B f ε := by
  by_contra! l
  obtain ⟨p,hp,k⟩ := udeg_spec B f e
  exact no_close_of_dual s o c p (hp.mono l) k
end Duality


theorem _root_.PartialComposition.Deg.lift {K Y : Type} {x : I → Ω → ℝ} {y : K → Y → ℝ} {p : Ω → ℝ} {m : ℕ} (h : Deg x d p)
    (S : Y → Prop) (u : Y → Ω) (r : I → Y → ℝ) (hr : ∀ i,Deg y m (r i))
    (e : ∀ i t,S t → r i t=x i (u t)) : ∃ P,Deg y (d*m) P ∧ ∀ t,S t → P t=p (u t) := by
  induction h with
  | const a => exact ⟨fun _ => a,Deg.constant a,fun _ _ => rfl⟩
  | var i => exact ⟨r i,by simpa using hr i,fun t k => e i t k⟩
  | add _ _ ih jh =>
    obtain ⟨P,a,b⟩ := ih; obtain ⟨Q,c,k⟩ := jh
    exact ⟨_,a.add c,fun t l => by simp only [b t l,k t l]⟩
  | mul _ _ ih jh =>
    obtain ⟨P,a,b⟩ := ih; obtain ⟨Q,c,k⟩ := jh
    exact ⟨_,by rw [Nat.add_mul]; exact a.mul c,fun t l => by simp only [b t l,k t l]⟩
  | mono _ l ih =>
    obtain ⟨P,a,b⟩ := ih; exact ⟨P,a.mono (Nat.mul_le_mul_right _ l),b⟩

section Product
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The dual block construction of Proposition 13. -/
def productDual (ψ : Cube ι → ℝ) (φ : Bool → Cube κ → ℝ) (x : ι → Cube κ) : ℝ :=
  ∑ z,ψ z*∏ i,φ (z i) (x i)

omit [Fintype ι] in
theorem affine_bool (a : Bool → ℝ) (i : ι) : Deg (ordinary ι).coord 1 (fun z : Cube ι => a (z i)) := by
  convert (Deg.constant (x:=(ordinary ι).coord) (d:=1) ((a true+a false)/2)).add
    ((Deg.var (x:=(ordinary ι).coord) i).smul ((a true-a false)/2)) using 1
  funext z; change a (z i) = _+_*sgn (z i); cases z i <;> simp [sgn] <;> ring

theorem product_orth (ψ : Cube ι → ℝ) (φ : Bool → Cube κ → ℝ) {a b : ℕ} (hb : 1≤b)
    (hψ : ∀ p,Deg (ordinary ι).coord (a-1) p → ∑ z,ψ z*p z=0)
    (hφ : ∀ m,Deg (ordinary κ).coord (b-1) m → ∑ y,φ true y*m y=∑ y,φ false y*m y)
    (P : Cube (ι × κ) → ℝ) (hP : Deg (ordinary _).coord D P) (hD : D<a*b) :
    ∑ x,productDual ψ φ x*P (joint x)=0 := by
  apply factor P hP (fun F => ∑ x,productDual ψ φ x*F x=0)
  · intro u v hu hv; simp only [mul_add,sum_add_distrib,hu,hv,add_zero]
  intro c n f hn hf
  let A := fun i (β : Bool) => ∑ y,φ β y*f i y
  have e : ∑ x,productDual ψ φ x*(c*∏ i,f i (x i))=c*∑ z,ψ z*∏ i,A i (z i) := by
    unfold productDual; simp_rw [sum_mul]; rw [sum_comm,mul_sum]
    apply sum_congr rfl; intro z _
    have k : ∀ x : ι → Cube κ,ψ z*(∏ i,φ (z i) (x i))*(c*∏ i,f i (x i)) =
        c*ψ z*∏ i,(φ (z i) (x i)*f i (x i)) := by intro x; rw [prod_mul_distrib]; ring
    simp_rw [k]; rw [← mul_sum,← Fintype.prod_sum (fun i y => φ (z i) y*f i y)]; ring
  rw [e]
  let S := univ.filter fun i => b≤n i
  have cs : S.card<a := by
    have k : S.card*b≤∑ i ∈ S,n i := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum S n b fun i h => (mem_filter.mp h).2
    have l : ∑ i ∈ S,n i≤∑ i,n i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (k.trans (l.trans hn)) hD)
  have same (i : ι) (h : i ∉ S) (β : Bool) : A i β=A i true := by
    simp only [S,mem_filter,mem_univ,true_and,not_le] at h
    cases β
    · exact (hφ _ ((hf i).mono (by omega))).symm
    · rfl
  have g (z : Cube ι) : ∏ i,A i (z i)=(∏ i ∈ Sᶜ,A i true)*∏ i ∈ S,A i (z i) := by
    rw [← prod_mul_prod_compl S,mul_comm]; congr 1
    exact prod_congr rfl fun i h => same i (mem_compl.mp h) _
  simp_rw [g]
  have d : Deg (ordinary ι).coord (a-1) (fun z => (∏ i ∈ Sᶜ,A i true)*∏ i ∈ S,A i (z i)) :=
    ((Deg.prod S (fun i (z : Cube ι) => A i (z i)) fun i _ => affine_bool _ i).smul _).mono (by omega)
  rw [hψ _ d,mul_zero]

end Product

section Exact
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- Polynomials on the block cube become polynomials on the joint cube. -/
theorem joint_deg {P : Blocks (fun _ : ι => κ) → ℝ} (h : Deg (blocks fun _ : ι => κ).coord D P) :
    Deg (ordinary (ι × κ)).coord D (fun y => P (fun i j => y (i,j))) := by
  have a := h.subst (y:=(ordinary (ι × κ)).coord) (a:=1) (fun y i j => y (i,j))
    (fun s => Deg.var (x:=(ordinary (ι × κ)).coord) (s.1,s.2))
  rwa [mul_one] at a

theorem exact_upper (f : Promise (Cube ι)) (g : Promise (Cube κ)) :
    udeg (blocks fun _ : ι => κ) (composition f fun _ => g) 0 ≤
      udeg (ordinary ι) f 0*udeg (ordinary κ) g 0 := by
  obtain ⟨p,hp,ep⟩ := udeg_spec (ordinary ι) f le_rfl
  obtain ⟨q,hq,eq⟩ := udeg_spec (ordinary κ) g le_rfl
  let J := fun _ : ι => κ
  let S := fun (t : Blocks J) => ∃ z,complete (fun _ => g) t z
  let u := fun (t : Blocks J) => if h : S t then h.choose else fun _ => true
  let r := fun i (t : Blocks J) => q (t i)
  have hr (i : ι) : Deg (blocks J).coord (udeg (ordinary κ) g 0) (r i) := by
    have a := hq.subst (y:=(blocks J).coord) (fun t => t i) (a:=1)
      (fun j => Deg.var (x:=(blocks J).coord) (Sigma.mk i j))
    rwa [mul_one] at a
  obtain ⟨P,hP,eP⟩ := hp.lift S u r hr (by
    intro i t h
    have c := h.choose_spec i
    simp only [r,u,dite_eq_left h]
    have k := abs_nonpos_iff.mp (eq _ _ c); rw [sub_eq_zero] at k
    rw [k]; rfl)
  apply udeg_le; refine ⟨hP,fun t w h => ?_⟩
  have s : S t := by
    by_contra k; simp only [composition,S] at h k; rw [dite_eq_right k] at h; simp at h
  rw [eP t s]
  have v : f (u t)=some w := by
    simp only [u,dite_eq_left s]; rw [← Spectral.complete_value f s.choose_spec]; exact h
  exact ep _ _ v

theorem exact_composition (f : Promise (Cube ι)) (g : Promise (Cube κ))
    (nf : Nonconstant f) (ng : Nonconstant g) :
    udeg (blocks fun _ : ι => κ) (composition f fun _ => g) 0 =
      udeg (ordinary ι) f 0*udeg (ordinary κ) g 0 := by
  apply le_antisymm (exact_upper f g)
  by_contra! hD
  set a := udeg (ordinary ι) f 0
  set b := udeg (ordinary κ) g 0
  have ha : 0<a := udeg_pos nf le_rfl one_pos
  have hb : 0<b := udeg_pos ng le_rfl one_pos
  obtain ⟨ψ,sψ,oψ,cψ⟩ := dual_of_lt (d:=a-1) (ordinary ι) f le_rfl (by omega)
  obtain ⟨χ,sχ,oχ,cχ⟩ := dual_of_lt (d:=b-1) (ordinary κ) g le_rfl (by omega)
  simp only [zero_mul] at cψ cχ
  let c := ∑ y,if g y=some true then χ y else 0
  have split (y : Cube κ) : χ y=(if g y=some true then χ y else 0)+(if g y=some false then χ y else 0) := by
    cases e : g y with
    | none => simp [sχ y (by simp [label,e])]
    | some w => cases w <;> simp
  have total : ∑ y,χ y=0 := by simpa using oχ (fun _ => 1) (Deg.constant 1)
  have cf : ∑ y,(if g y=some false then χ y else 0)= -c := by
    have k := congrArg (fun F => ∑ y,F y) (funext split); simp only [sum_add_distrib] at k
    linarith
  have lab : ∑ y,χ y*label g y=2*c := by
    have k (y : Cube κ) : χ y*label g y=(if g y=some true then χ y else 0)-(if g y=some false then χ y else 0) := by
      cases e : g y with
      | none => simp [sχ y (by simp [label,e])]
      | some w => cases w <;> simp [label,e,sgn]
    simp only [k,sum_sub_distrib,cf]; ring
  have cp : 0<c := by linarith
  let φ := fun (β : Bool) (y : Cube κ) => if β then (if g y=some true then χ y/c else 0)
    else (if g y=some false then -χ y/c else 0)
  have φone (β : Bool) : ∑ y,φ β y=1 := by
    cases β
    · simp only [φ,Bool.false_eq_true,ite_false]
      rw [show (∑ y,if g y=some false then -χ y/c else 0)=-(∑ y,if g y=some false then χ y else 0)/c by
        rw [← sum_neg_distrib,sum_div]; apply sum_congr rfl; intro y _; split <;> ring]
      rw [cf,neg_neg,div_self cp.ne']
    · simp only [φ,ite_true]
      rw [show (∑ y,if g y=some true then χ y/c else 0)=c/c by
        rw [sum_div]; apply sum_congr rfl; intro y _; split <;> ring]
      exact div_self cp.ne'
  have hφ (m : Cube κ → ℝ) (hm : Deg (ordinary κ).coord (b-1) m) :
      ∑ y,φ true y*m y=∑ y,φ false y*m y := by
    have k := oχ m hm
    rw [← sub_eq_zero,← sum_sub_distrib]
    have l : ∀ y,φ true y*m y-φ false y*m y=(χ y*m y)/c := by
      intro y; cases e : g y with
      | none => simp [φ,e,sχ y (by simp [label,e])]
      | some w => cases w <;> simp [φ,e] <;> ring
    simp only [l,← sum_div,k,zero_div]
  obtain ⟨P,hP,eP⟩ := udeg_spec (blocks fun _ : ι => κ) (composition f fun _ => g) le_rfl
  have orth := product_orth ψ φ (a:=a) (b:=b) hb oψ hφ _ (joint_deg hP) hD
  have val : ∑ x,productDual ψ φ x*P x=∑ z,ψ z*label f z := by
    unfold productDual; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro z _
    by_cases l : label f z=0
    · simp [sψ z l]
    obtain ⟨w,hw⟩ := label_some l
    have k (x : Blocks fun _ : ι => κ) : ψ z*(∏ i,φ (z i) (x i))*P x=ψ z*label f z*∏ i,φ (z i) (x i) := by
      by_cases t : ∏ i,φ (z i) (x i)=0
      · simp [t]
      have m (i : ι) : g (x i)=some (z i) := by
        have n := prod_ne_zero_iff.mp t i (mem_univ _)
        simp only [φ] at n; cases e : z i <;> rw [e] at n <;> simp only [ite_true,Bool.false_eq_true,ite_false] at n
        · by_contra o; exact n (by simp [o])
        · by_contra o; exact n (by simp [o])
      have v := Spectral.complete_value (g:=fun _ => g) f (x:=x) (z:=z) m
      have r := eP x w (v.trans hw)
      rw [abs_nonpos_iff,sub_eq_zero] at r
      rw [r,(label_ne hw).1]; ring
    simp_rw [k]; rw [← mul_sum,← Fintype.prod_sum (fun i y => φ (z i) y)]
    simp [φone]
  have : ∑ x,productDual ψ φ x*P x=0 := orth
  linarith

#print axioms exact_composition
end Exact

end
end PartialComposition.Unbounded
