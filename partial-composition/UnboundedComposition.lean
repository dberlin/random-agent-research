module
public import ExactComposition
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Round Interpolate Secret
open scoped Classical
noncomputable section

/-! Proposition 14 of the paper: approximate degree `u = udeg · · (1/3)` of a
composition when the global bound is dropped. Part (1) is `unbounded_upper`;
part (2) is `outer_lower`, `inner_lower`, `sign_lower` and `inner_ninth`. -/

theorem cubic_mono {a t : ℝ} (h0 : 0≤a) (h : a≤t) (h1 : t≤1) : cubic a≤cubic t := by
  unfold cubic; nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤3-t^2-t*a-a^2 by nlinarith)]

theorem boost_four {t : ℝ} (a : 1/4≤t) (b : t≤1) : 2/3 ≤ iter 4 t := by
  simp only [iter]
  have b1 := (step (by linarith) b).2
  have s1 : 1/3≤cubic t := amplify_quarter a b
  have b2 := (step (by linarith) b1).2
  have s2 : 13/27≤cubic (cubic t) := by
    have k := cubic_mono (by norm_num) s1 b1; norm_num [cubic] at k ⊢; linarith
  have b3 := (step (by linarith) b2).2
  have s3 : 13117/19683≤cubic (cubic (cubic t)) := by
    have k := cubic_mono (by norm_num) s2 b2; norm_num [cubic] at k ⊢; linarith
  have k := cubic_mono (by norm_num) s3 b3; norm_num [cubic] at k ⊢; linarith

theorem boost_two {t : ℝ} (a : 1/4≤t) (b : t≤1) : 1/2 ≤ iter 2 t := by
  simp only [iter]
  have b1 := (step (by linarith) b).2
  have s1 : 47/128≤cubic t := by
    have k := cubic_mono (by norm_num) a b; norm_num [cubic] at k ⊢; linarith
  have k := cubic_mono (by norm_num) s1 b1; norm_num [cubic] at k ⊢; linarith

theorem _root_.PartialComposition.Deg.extend {K Y Z : Type} {x : K → Y → ℝ} {v : Z → Y}
    {p : Z → ℝ} {d : ℕ} (h : Deg (fun s t => x s (v t)) d p) : ∃ q,Deg x d q ∧ ∀ t,q (v t)=p t := by
  induction h with
  | const a => exact ⟨fun _ => a,Deg.const a,fun _ => rfl⟩
  | var s => exact ⟨x s,Deg.var s,fun _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨P,a,b⟩ := ih; obtain ⟨Q,c,k⟩ := jh; exact ⟨_,a.add c,fun t => by simp only [b,k]⟩
  | mul _ _ ih jh =>
    obtain ⟨P,a,b⟩ := ih; obtain ⟨Q,c,k⟩ := jh; exact ⟨_,a.mul c,fun t => by simp only [b,k]⟩
  | mono _ l ih => obtain ⟨P,a,b⟩ := ih; exact ⟨P,a.mono l,b⟩

section Upper
variable {I : Type} [Fintype I] {J : I → Type} [∀ i,Fintype (J i)]

/-- Inputs on which every block is legal for its inner function. -/
def Legal (g : ∀ i,Promise (Cube (J i))) := {t : Blocks J // ∀ i,(g i (t i)).isSome}

/-- Proposition 14(1): `u(f∘g) = O(b(f) u(g))`. Rounding (Lemma 4) is applied only on
inputs whose blocks are all legal, where the inner approximants are bounded. -/
theorem unbounded_upper : ∃ C : ℕ,0<C ∧ ∀ (I : Type) [Fintype I] (J : I → Type) [∀ i,Fintype (J i)]
    (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J i))),
    udeg (blocks J) (composition f g) (1/3) ≤
      C*bdeg f*(univ.sup fun i => udeg (ordinary (J i)) (g i) (1/3)) := by
  obtain ⟨B,hB⟩ := Round.sequence
  refine ⟨3^4*(9*(1458*4^B)),by positivity,fun I _ J _ f g => ?_⟩
  set m := univ.sup fun i => udeg (ordinary (J i)) (g i) (1/3)
  let v : Legal g → Blocks J := Subtype.val
  let x' := fun s (t : Legal g) => (blocks J).coord s (v t)
  obtain ⟨p,e,b,l⟩ := optimal (ordinary I) f
  obtain ⟨F,t,q⟩ := polynomial e x'
  choose Q hQ using fun i => udeg_spec (ordinary (J i)) (g i) (by norm_num : (0:ℝ)≤1/3)
  let r := fun i (u : Legal g) => 3/4*Q i (v u i)
  have D (i : I) : Deg x' m (r i) := by
    have a := (hQ i).1.subst (y:=x') (fun u => v u i) (a:=1) (fun j => Deg.var (x:=x') (Sigma.mk i j))
    rw [mul_one] at a
    exact (a.mono (le_sup (f:=fun i => udeg (ordinary (J i)) (g i) (1/3)) (mem_univ i))).smul _
  have leg (i : I) (u : Legal g) : ∃ k,g i (v u i)=some k ∧ 1/2≤sgn k*r i u ∧ |r i u|≤1 := by
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (u.2 i)
    have a := abs_le.mp ((hQ i).2 _ k hk)
    refine ⟨k,hk,?_,?_⟩ <;> cases k <;>
      simp only [r,sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul,abs_le] at a ⊢ <;>
      first | linarith | (constructor <;> linarith)
  have hr (i : I) (u : Legal g) : |r i u|≤1 := by obtain ⟨_,_,_,h⟩ := leg i u; exact h
  let y := fun i u => H (r i u)
  let A := fun j i u => approx (B+j) (r i u)
  have unit (z : Legal g) (a : I → ℝ) (g : ∀ i,|a i|≤1) : ‖F z (fun i => a i)‖≤1 := by
    rw [q,Complex.norm_real,Real.norm_eq_abs]; exact bounded g b
  have AD (j : ℕ) (i : I) : Deg x' (1458*4^B*m*4^j) (A j i) := by
    apply (approx_deg (D i) (B+j)).mono; rw [pow_add]; exact le_of_eq (by ring)
  obtain ⟨Z,L,U⟩ := Smooth.smooth t unit A AD y (fun _ _ => range_H _) (fun j i z => hB j _ (hr i z))
  have o (u : Legal g) : ∀ i k,g i (v u i)=some k → y i u=sgn k := by
    intro i k hk; obtain ⟨k',hk',a,_⟩ := leg i u
    rw [hk] at hk'; cases Option.some.inj hk'
    unfold y; cases k <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at a ⊢
    · rw [← neg_eq_iff_eq_neg,← Hodd]; apply outside; linarith
    · exact outside (by linarith)
  have vv (u : Legal g) : |value p (fun i => y i u)-Z u|≤1/32 := by
    have a := U u; rw [q,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at a; exact a
  let Y := fun u => Z u/(33/32)
  have y0 (u : Legal g) : |Y u|≤1 := by
    have a := abs_le.mp (vv u)
    have c := abs_le.mp (bounded (y:=fun i => y i u) (fun _ => range_H _) b)
    unfold Y; rw [abs_le]; constructor <;> linarith
  have marg (u : Legal g) (w : Bool) (h : composition f g (v u)=some w) : 1/4≤sgn w*Y u := by
    have G := combine_legal f g p l (v u) (fun i => y i u) (fun _ => range_H _) (o u) w
      (composition_le_wildcard f g _ _ h)
    have a := abs_le.mp (vv u)
    cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at G ⊢ <;>
      unfold Y <;> linarith
  have W' : Deg x' (3^4*(9*bdeg f*(1458*4^B*m))) (fun u => iter 4 (Y u)) := iter_deg (L.div (33/32)) 4
  obtain ⟨W,hW,eW⟩ := Deg.extend (x:=(blocks J).coord) (v:=v) W'
  apply udeg_le; refine ⟨hW.mono (le_of_eq (by ring)),fun t w h => ?_⟩
  have s : ∀ i,(g i (t i)).isSome := by
    intro i; unfold composition at h; split at h
    · rename_i k; rw [k.choose_spec i]; rfl
    · simp at h
  have k := eW ⟨t,s⟩; simp only [v] at k; rw [k]
  have a := marg ⟨t,s⟩ w h; have c := abs_le.mp (y0 ⟨t,s⟩)
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at a ⊢
  · have j := boost_four a (by linarith); have n := preserves (y0 ⟨t,s⟩) 4
    rw [← neg_neg (Y ⟨t,s⟩),odd] at n ⊢; rw [abs_neg] at n
    rw [abs_le] at n ⊢; constructor <;> linarith
  · have j := boost_four a c.2; have n := abs_le.mp (preserves (y0 ⟨t,s⟩) 4)
    rw [abs_le]; constructor <;> linarith

#print axioms unbounded_upper
end Upper


section Sign
variable {I Ω : Type} [Fintype Ω] {d : ℕ}

/-- Sign degree on the promise: the least degree of a polynomial with the sign of `f`
on `dom f`. -/
def sdeg (B : Bits I Ω) (f : Promise Ω) : ℕ :=
  sInf {d | ∃ p,Deg B.coord d p ∧ ∀ z w,f z=some w → 0<sgn w*p z}

omit [Fintype Ω] in
theorem sdeg_le {B : Bits I Ω} {f : Promise Ω} {p : Ω → ℝ} (h : Deg B.coord d p)
    (k : ∀ z w,f z=some w → 0<sgn w*p z) : sdeg B f≤d := Nat.sInf_le ⟨p,h,k⟩

/-- Gordan-type duality for sign degree. -/
theorem sign_dual {x : I → Ω → ℝ} (f : Promise Ω)
    (h : ∀ p,Deg x d p → ¬ ∀ z w,f z=some w → 0<sgn w*p z) :
    ∃ ψ : Ω → ℝ,(∀ z,label f z=0 → ψ z=0) ∧ (∀ z,0≤label f z*ψ z) ∧
      (∀ p,Deg x d p → ∑ z,ψ z*p z=0) ∧ 0<∑ z,ψ z*label f z := by
  let U := {q : Ω → ℝ | ∀ z,label f z≠0 → 0<label f z*q z}
  have Uo : IsOpen U := by
    have k : U=⋂ z,{q : Ω → ℝ | label f z≠0 → 0<label f z*q z} := by ext; simp [U]
    rw [k]; apply isOpen_iInter_of_finite; intro z; by_cases h : label f z=0
    · have u : {q : Ω → ℝ | label f z≠0 → 0<label f z*q z}=Set.univ := by ext q; simp [h]
      rw [u]; exact isOpen_univ
    · simp only [ne_eq,h,not_false_eq_true,true_implies]
      exact isOpen_lt continuous_const (continuous_const.mul (continuous_apply z))
  have Uv : Convex ℝ U := by
    intro q hq r hr a b ha hb hab z hz
    have u := hq z hz; have w := hr z hz
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases lt_or_eq_of_le ha with ha'|ha'
    · nlinarith [mul_pos ha' u,mul_nonneg hb w.le]
    · subst ha'; rw [zero_add] at hab; subst hab; simpa using w
  have dj : Disjoint U (space x d : Set (Ω → ℝ)) := by
    rw [Set.disjoint_left]; intro q hq hs; apply h q hs; intro z w hz
    obtain ⟨l,nz⟩ := label_ne hz; rw [← l]; exact hq z nz
  obtain ⟨L,a,u,v⟩ := geometric_hahn_banach_open Uv Uo (space x d).convex dj
  have a0 : a≤0 := by have k := v 0 (space x d).zero_mem; rwa [map_zero] at k
  have zero (p : Ω → ℝ) (hp : Deg x d p) : L p=0 := by
    by_contra r
    have k := v (((a-1)/L p) • p) ((space x d).smul_mem _ hp)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ r] at k; linarith
  let ψ := fun z => -L (Pi.single z 1)
  have val (q : Ω → ℝ) : ∑ z,ψ z*q z= -L q := by
    rw [expand_functional L q,← sum_neg_distrib]; apply sum_congr rfl; intro z _; simp only [ψ]; ring
  have lab : label f ∈ U := by
    intro z hz; rcases signs f z with k|k|k
    · exact absurd k hz
    · rw [k]; norm_num
    · rw [k]; norm_num
  have ul := u _ lab
  have off (z : Ω) (hz : label f z=0) : ψ z=0 := by
    by_contra k
    have mem (t : ℝ) : label f+t • Pi.single z 1 ∈ U := by
      intro z' hz'; have n : z'≠z := fun e => hz' (e ▸ hz)
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,n,ite_false,mul_zero,add_zero]
      exact lab z' hz'
    have k1 := u _ (mem ((L (label f)-a)/ψ z))
    have e : (L (label f)-a)/ψ z*ψ z=L (label f)-a := div_mul_cancel₀ _ k
    rw [map_add,map_smul,smul_eq_mul,show L (Pi.single z 1)= -ψ z by simp [ψ]] at k1
    linarith
  have sign (z : Ω) : 0≤label f z*ψ z := by
    by_cases hz : label f z=0
    · rw [hz,zero_mul]
    by_contra k; push Not at k
    have one : label f z*label f z=1 := by rcases signs f z with h|h|h <;> simp_all
    have mem (t : ℝ) (ht : 0≤t) : label f+(t*label f z) • Pi.single z 1 ∈ U := by
      intro z' hz'; by_cases n : z'=z
      · subst n; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one]
        nlinarith
      · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,n,ite_false,mul_zero,add_zero]
        exact lab z' hz'
    have pos : 0 < -(label f z*ψ z) := by linarith
    have k1 := u _ (mem ((a-L (label f))/(-(label f z*ψ z))) (div_nonneg (by linarith) pos.le))
    have e : (a-L (label f))/(-(label f z*ψ z))*(-(label f z*ψ z))=a-L (label f) :=
      div_mul_cancel₀ _ pos.ne'
    rw [map_add,map_smul,smul_eq_mul,show L (Pi.single z 1)= -ψ z by simp [ψ]] at k1
    nlinarith
  refine ⟨ψ,off,sign,fun p hp => by rw [val,zero p hp,neg_zero],?_⟩
  rw [val]; linarith

theorem sign_dual_of_lt [Fintype I] (B : Bits I Ω) (f : Promise Ω) (h : d<sdeg B f) :
    ∃ ψ : Ω → ℝ,(∀ z,label f z=0 → ψ z=0) ∧ (∀ z,0≤label f z*ψ z) ∧
      (∀ p,Deg B.coord d p → ∑ z,ψ z*p z=0) ∧ 0<∑ z,ψ z*label f z :=
  sign_dual f fun _ hp k => h.not_ge (sdeg_le hp k)

end Sign

section Lower
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ε : ℝ}

/-- Splitting a dual for the inner function by output, normalized to unit sums. -/
theorem halves (g : Promise (Cube κ)) (χ : Cube κ → ℝ) (b : ℕ) (sχ : ∀ y,label g y=0 → χ y=0)
    (oχ : ∀ m,Deg (ordinary κ).coord b m → ∑ y,χ y*m y=0) (pos : 0<∑ y,χ y*label g y) :
    ∃ φ : Bool → Cube κ → ℝ,(∀ β,∑ y,φ β y=1) ∧
      (∀ m,Deg (ordinary κ).coord b m → ∑ y,φ true y*m y=∑ y,φ false y*m y) ∧
      (∀ β y,φ β y≠0 → g y=some β) ∧
      ((∀ y,0≤label g y*χ y) → ∀ β y,0≤φ β y) ∧
      ((∑ y,|φ true y|) + ∑ y,|φ false y|) * (∑ y,χ y*label g y) = 2 * ∑ y,|χ y| := by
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
  refine ⟨fun β y => if g y=some β then sgn β*χ y/c else 0,?_,?_,?_,?_,?_⟩
  · intro β; dsimp only
    have k : (∑ y,if g y=some β then sgn β*χ y/c else 0)=sgn β*(∑ y,if g y=some β then χ y else 0)/c := by
      rw [mul_sum,sum_div]; apply sum_congr rfl; intro y _; split <;> simp
    rw [k]; cases β
    · rw [cf]; simp only [sgn,Bool.false_eq_true,ite_false]; rw [neg_one_mul,neg_neg]; exact div_self cp.ne'
    · simp only [sgn,ite_true,one_mul]; exact div_self cp.ne'
  · intro m hm; dsimp only
    rw [← sub_eq_zero,← sum_sub_distrib]
    have l : ∀ y,(if g y=some true then sgn true*χ y/c else 0)*m y-
        (if g y=some false then sgn false*χ y/c else 0)*m y=(χ y*m y)/c := by
      intro y; cases e : g y with
      | none => simp [sχ y (by simp [label,e])]
      | some w => cases w <;> simp [sgn] <;> ring
    simp only [l,← sum_div,oχ m hm,zero_div]
  · intro β y h; dsimp only at h; by_contra k; exact h (by simp [k])
  · intro sg β y; dsimp only; split
    · rename_i e; have k := sg y; rw [(label_ne e).1] at k; exact div_nonneg k cp.le
    · exact le_rfl
  · rw [lab,← sum_add_distrib,sum_mul,mul_sum univ (fun y => |χ y|)]
    apply sum_congr rfl
    intro y _
    dsimp only
    cases e : g y with
    | none => simp [sχ y (by simp [label,e])]
    | some w =>
      cases w <;> simp [sgn,abs_div,abs_of_pos cp] <;> field_simp

omit [Fintype κ] in
theorem label_composition (f : Promise (Cube ι)) (g : Promise (Cube κ)) {x : Blocks fun _ : ι => κ}
    {z : Cube ι} (h : complete (fun _ => g) x z) : label (composition f fun _ => g) x=label f z := by
  simp only [label,Spectral.complete_value f h]

omit [Fintype κ] in
theorem prod_ne {φ : Bool → Cube κ → ℝ} {g : Promise (Cube κ)} (supp : ∀ β y,φ β y≠0 → g y=some β)
    {z : Cube ι} {x : Blocks fun _ : ι => κ} (h : ∏ i,φ (z i) (x i)≠0) : complete (fun _ => g) x z :=
  fun i => supp _ _ (prod_ne_zero_iff.mp h i (mem_univ _))

theorem product_corr (ψ : Cube ι → ℝ) (φ : Bool → Cube κ → ℝ) (f : Promise (Cube ι)) (g : Promise (Cube κ))
    (sψ : ∀ z,label f z=0 → ψ z=0) (one : ∀ β,∑ y,φ β y=1) (supp : ∀ β y,φ β y≠0 → g y=some β)
    (V : Blocks (fun _ : ι => κ) → ℝ)
    (hV : ∀ x z,complete (fun _ => g) x z → label f z≠0 → V x=label f z) :
    ∑ x,productDual ψ φ x*V x=∑ z,ψ z*label f z := by
  unfold productDual; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro z _
  by_cases l : label f z=0
  · simp [sψ z l]
  have k (x : Blocks fun _ : ι => κ) : ψ z*(∏ i,φ (z i) (x i))*V x=ψ z*label f z*∏ i,φ (z i) (x i) := by
    by_cases t : ∏ i,φ (z i) (x i)=0
    · simp [t]
    rw [hV x z (prod_ne supp t) l]; ring
  simp_rw [k]; rw [← mul_sum,← Fintype.prod_sum (fun i y => φ (z i) y)]
  simp [one]

omit [Fintype κ] in
theorem product_supp (ψ : Cube ι → ℝ) (φ : Bool → Cube κ → ℝ) (f : Promise (Cube ι)) (g : Promise (Cube κ))
    (sψ : ∀ z,label f z=0 → ψ z=0) (supp : ∀ β y,φ β y≠0 → g y=some β) (x : Blocks fun _ : ι => κ)
    (h : label (composition f fun _ => g) x=0) : productDual ψ φ x=0 := by
  apply sum_eq_zero; intro z _
  by_cases t : ∏ i,φ (z i) (x i)=0
  · rw [t,mul_zero]
  rw [sψ z (by rw [← label_composition f g (prod_ne supp t)]; exact h),zero_mul]

theorem product_norm (ψ : Cube ι → ℝ) (φ : Bool → Cube κ → ℝ) {L : ℝ}
    (cap : ∀ β, (∑ y,|φ β y|) ≤ L) :
    ∑ x,|productDual ψ φ x| ≤ L ^ Fintype.card ι * ∑ z,|ψ z| := by
  calc
    _ ≤ ∑ x : Blocks fun _ : ι => κ,∑ z,abs (ψ z)*∏ i,|φ (z i) (x i)| := by
      apply sum_le_sum; intro x _; apply (abs_sum_le_sum_abs ..).trans; apply le_of_eq
      simp only [abs_mul,Finset.abs_prod]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]; apply sum_le_sum; intro z _
      rw [← mul_sum,← Fintype.prod_sum (fun i y => |φ (z i) y|),mul_comm (L ^ _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ∑ y,|φ (z i) y|)
        (g:=fun _ => L) (fun _ _ => by positivity) (fun i _ => cap (z i))

private theorem transfer_lower (f : Promise (Cube ι)) (g : Promise (Cube κ)) {α L : ℝ}
    (e : 0 ≤ ε) (cost : ε * L ^ Fintype.card ι ≤ α) (outer : 0 ≤ α)
    {b : ℕ} (hb : 0 < b) (φ : Bool → Cube κ → ℝ) (one : ∀ β,∑ y,φ β y=1)
    (hφ : ∀ m,Deg (ordinary κ).coord (b-1) m → ∑ y,φ true y*m y=∑ y,φ false y*m y)
    (supp : ∀ β y,φ β y≠0 → g y=some β) (cap : ∀ β, (∑ y,|φ β y|) ≤ L) :
    udeg (ordinary ι) f α * b ≤ udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε := by
  set a := udeg (ordinary ι) f α
  rcases Nat.eq_zero_or_pos a with ha|ha
  · rw [ha,zero_mul]; exact Nat.zero_le _
  obtain ⟨ψ,sψ,oψ,cψ⟩ := dual_of_lt (d:=a-1) (ordinary ι) f outer (by omega)
  have l := lt_of_dual (d:=a*b-1) (blocks fun _ : ι => κ) (f:=composition f fun _ => g)
    (ψ:=productDual ψ φ) e (product_supp ψ φ f g sψ supp)
    (fun p hp => product_orth ψ φ (a:=a) (b:=b) hb oψ hφ _ (joint_deg hp)
      (by have := Nat.mul_pos ha hb; omega)) (by
      rw [product_corr ψ φ f g sψ one supp _ (fun x z h _ => label_composition f g h)]
      apply lt_of_le_of_lt _ cψ
      apply (mul_le_mul_of_nonneg_left (product_norm ψ φ cap) e).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right cost (by positivity))
  have := Nat.mul_pos ha hb; omega

/-- Proposition 14(2), third term: `u_ε(f∘g) ≥ u_ε(f) · deg_±(g)`. -/
theorem sign_lower (f : Promise (Cube ι)) (g : Promise (Cube κ)) (e : 0≤ε) :
    udeg (ordinary ι) f ε*sdeg (ordinary κ) g≤udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε := by
  set b := sdeg (ordinary κ) g
  rcases Nat.eq_zero_or_pos b with hb|hb
  · rw [hb,mul_zero]; exact Nat.zero_le _
  obtain ⟨χ,sχ,gχ,oχ,cχ⟩ := sign_dual_of_lt (d:=b-1) (ordinary κ) g (by omega)
  obtain ⟨φ,one,hφ,supp,nn,_⟩ := halves g χ (b-1) sχ oχ cχ
  apply transfer_lower f g (L:=1) e (by simp) e hb φ one hφ supp
  intro β
  simp only [abs_of_nonneg (nn gχ β _),one,le_refl]

/-- Signed inner halves need not be positive. Their combined variation is at
most `2/δ`, and each already costs at least one. -/
theorem priced_halves (g : Promise (Cube κ)) {δ L : ℝ} {b : ℕ}
    (inner : 0 < δ) (price : 2 ≤ δ * (L+1)) (hb : b < udeg (ordinary κ) g δ) :
    ∃ φ : Bool → Cube κ → ℝ, (∀ β,∑ y,φ β y=1) ∧
      (∀ m,Deg (ordinary κ).coord b m → ∑ y,φ true y*m y=∑ y,φ false y*m y) ∧
      (∀ β y,φ β y≠0 → g y=some β) ∧ ∀ β, (∑ y,|φ β y|) ≤ L := by
  obtain ⟨χ,sχ,oχ,cχ⟩ := dual_of_lt (ordinary κ) g inner.le hb
  have pos := lt_of_le_of_lt (by positivity) cχ
  obtain ⟨φ,one,hφ,supp,_,mass⟩ := halves g χ b sχ oχ pos
  refine ⟨φ,one,hφ,supp,?_⟩
  have lower (β) : 1 ≤ ∑ y,|φ β y| := by
    simpa only [one,abs_one] using abs_sum_le_sum_abs (fun y => φ β y) univ
  have both : (∑ y,|φ true y|) + ∑ y,|φ false y| ≤ L+1 := by
    apply le_of_mul_le_mul_right _ pos
    rw [mass]
    calc
      _ ≤ δ * (L+1) * ∑ y,|χ y| := mul_le_mul_of_nonneg_right price (by positivity)
      _ = (L+1) * (δ * ∑ y,|χ y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cχ.le (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ δ * (L+1)) inner)
  intro β
  cases β <;> linarith [lower true,lower false]

theorem precision_lower (f : Promise (Cube ι)) (g : Promise (Cube κ)) {α δ L : ℝ}
    (outer : 0 ≤ α) (inner : 0 < δ) (price : 2 ≤ δ * (L+1))
    (e : 0 ≤ ε) (cost : ε * L ^ Fintype.card ι ≤ α) :
    udeg (ordinary ι) f α * udeg (ordinary κ) g δ ≤
      udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε := by
  set b := udeg (ordinary κ) g δ
  rcases Nat.eq_zero_or_pos b with hb|hb
  · rw [hb,mul_zero]; exact Nat.zero_le _
  obtain ⟨φ,one,hφ,supp,cap⟩ := priced_halves g (b:=b-1) inner price (by omega)
  exact transfer_lower f g e cost outer hb φ one hφ supp cap

#check priced_halves
#print axioms priced_halves
#check precision_lower
#print axioms precision_lower

/-- Proposition 14(2), first term: `u_ε(f∘g) ≥ u_ε(f)`. -/
theorem outer_lower (f : Promise (Cube ι)) (g : Promise (Cube κ)) (ng : Nonconstant g) (e : 0≤ε) :
    udeg (ordinary ι) f ε≤udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε := by
  obtain ⟨P,hP,eP⟩ := udeg_spec (blocks fun _ : ι => κ) (composition f fun _ => g) e
  choose o ho using ng
  let v := fun (z : Cube ι) (i : ι) => o (z i)
  have k : ∀ s,Deg (ordinary ι).coord 1 (fun z => (blocks fun _ : ι => κ).coord s (v z)) :=
    fun s => affine_bool (fun β => bit s.2 (o β)) s.1
  have d := hP.subst v k; rw [mul_one] at d
  apply udeg_le; refine ⟨d,fun z w h => eP _ _ ?_⟩
  exact (Spectral.complete_value (g:=fun _ => g) f (x:=v z) (z:=z) (fun i => ho _)).trans h

theorem sum_pair (u w : Cube κ → ℝ) : ∑ x : Bool → Cube κ,u (x true)*w (x false)=(∑ y,u y)*∑ y,w y := by
  have k := (Fintype.prod_sum (fun (b : Bool) y => if b then u y else w y)).symm
  simpa [Fintype.prod_bool] using k

/-- Proposition 14(2), second term: `u_ε(f∘g) ≥ u_{√ε}(g)`, through the restriction to two
identified blocks and the antisymmetric product of the two halves of a dual for `g`. -/
theorem inner_lower (f : Promise (Cube ι)) (g : Promise (Cube κ)) (nf : Nonconstant f)
    (ng : Nonconstant g) (e : 0≤ε) :
    udeg (ordinary κ) g (Real.sqrt ε)≤udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε := by
  set s := Real.sqrt ε
  have s0 : 0≤s := Real.sqrt_nonneg _
  have ss : s^2=ε := Real.sq_sqrt e
  by_contra! hD
  set D := udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε
  obtain ⟨χ,sχ,oχ,cχ⟩ := dual_of_lt (d:=D) (ordinary κ) g s0 hD
  obtain ⟨P,hP,eP⟩ := udeg_spec (blocks fun _ : ι => κ) (composition f fun _ => g) e
  obtain ⟨zp,hp⟩ := nf true; obtain ⟨zm,hm⟩ := nf false
  choose o ho using ng
  let Φ := fun (x : Bool → Cube κ) (i : ι) => if zp i=zm i then o (zp i) else x (zp i)
  let p := fun (y : Cube (Bool × κ)) => P (Φ fun b j => y (b,j))
  have dp : Deg (ordinary (Bool × κ)).coord D p := by
    have k : ∀ t,Deg (ordinary (Bool × κ)).coord 1
        (fun y => (blocks fun _ : ι => κ).coord t (Φ fun b j => y (b,j))) := by
      intro t; simp only [Bits.coord,blocks,bit,Φ]
      by_cases h : zp t.1=zm t.1
      · simp only [h,ite_true]; exact Deg.constant _
      · simp only [h,ite_false]; exact Deg.var (x:=(ordinary (Bool × κ)).coord) (zp t.1,t.2)
    have a := hP.subst _ k; rwa [mul_one] at a
  let φp := fun y => if g y=some true then χ y else 0
  let φm := fun y => if g y=some false then -χ y else 0
  have split (y : Cube κ) : χ y=φp y-φm y := by
    simp only [φp,φm]; cases h : g y with
    | none => simp [sχ y (by simp [label,h])]
    | some w => cases w <;> simp
  have total : ∑ y,χ y=0 := by simpa using oχ (fun _ => 1) (Deg.constant 1)
  set c := ∑ y,φp y
  have cm : ∑ y,φm y=c := by
    have k := congrArg (fun F => ∑ y,F y) (funext split); simp only [sum_sub_distrib] at k; linarith
  have lab : ∑ y,χ y*label g y=2*c := by
    have k (y : Cube κ) : χ y*label g y=φp y+φm y := by
      simp only [φp,φm]; cases h : g y with
      | none => simp [sχ y (by simp [label,h])]
      | some w => cases w <;> simp [label,h,sgn]
    simp only [k,sum_add_distrib,cm]; ring
  set A := ∑ y,|φp y|
  set B := ∑ y,|φm y|
  have nrm : ∑ y,|χ y|=A+B := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
    simp only [φp,φm]; cases h : g y with
    | none => simp [sχ y (by simp [label,h])]
    | some w => cases w <;> simp
  have same (m : Cube κ → ℝ) (hm : Deg (ordinary κ).coord D m) : ∑ y,φp y*m y=∑ y,φm y*m y := by
    have k := oχ m hm; simp only [split,sub_mul,sum_sub_distrib] at k; linarith
  let Ψ := fun (x : Bool → Cube κ) => φp (x true)*φm (x false)-φm (x true)*φp (x false)
  have orth : ∑ x,Ψ x*p (joint x)=0 := by
    apply factor p dp (fun F => ∑ x,Ψ x*F x=0)
    · intro u v hu hv; simp only [mul_add,sum_add_distrib,hu,hv,add_zero]
    intro c' n f hn hf
    have q : ∀ x : Bool → Cube κ,Ψ x*(c'*∏ b,f b (x b)) =
        c'*((φp (x true)*f true (x true))*(φm (x false)*f false (x false)))-
        c'*((φm (x true)*f true (x true))*(φp (x false)*f false (x false))) := by
      intro x; simp only [Ψ,Fintype.prod_bool]; ring
    have s1 := sum_pair (fun y => φp y*f true y) (fun y => φm y*f false y)
    have s2 := sum_pair (fun y => φm y*f true y) (fun y => φp y*f false y)
    simp only [q,sum_sub_distrib,← mul_sum,s1,s2]
    have t := same (f true) ((hf true).mono (by simp at hn; omega))
    have u := same (f false) ((hf false).mono (by simp at hn; omega))
    rw [t,u]; ring
  -- correlation and error
  have legal (x : Bool → Cube κ) (b : Bool) (h1 : g (x true)=some b) (h2 : g (x false)=some (!b)) :
      composition f (fun _ => g) (Φ x)=some b := by
    have k : complete (fun _ => g) (Φ x) (if b then zp else zm) := by
      intro i; simp only [Φ]
      by_cases h : zp i=zm i
      · simp only [h,ite_true]; rw [ho]; cases b <;> simp [h]
      · simp only [h,ite_false]
        have n : zm i=!zp i := by cases a : zp i <;> cases a' : zm i <;> simp_all
        cases a : zp i <;> cases b <;> simp_all
    rw [Spectral.complete_value f k]; cases b <;> simp [hp,hm]
  have pt (x : Bool → Cube κ) : Ψ x*label (composition f fun _ => g) (Φ x)=
      φp (x true)*φm (x false)+φm (x true)*φp (x false) := by
    by_cases t1 : φp (x true)*φm (x false)=0
    · by_cases t2 : φm (x true)*φp (x false)=0
      · simp [Ψ,t1,t2]
      have a1 : g (x true)=some false := by
        by_contra k; apply t2; simp [φm,k]
      have a2 : g (x false)=some true := by
        by_contra k; apply t2; simp [φp,k]
      rw [show label (composition f fun _ => g) (Φ x)=-1 by simp [label,legal x false a1 a2,sgn]]
      simp only [Ψ,t1]; ring
    · have a1 : g (x true)=some true := by
        by_contra k; apply t1; simp [φp,k]
      have a2 : g (x false)=some false := by
        by_contra k; apply t1; simp [φm,k]
      have t2 : φm (x true)*φp (x false)=0 := by simp [φm,φp,a1]
      rw [show label (composition f fun _ => g) (Φ x)=1 by simp [label,legal x true a1 a2,sgn]]
      simp only [Ψ,t2]; ring
  have corr : ∑ x,Ψ x*label (composition f fun _ => g) (Φ x)=2*c^2 := by
    have s1 := sum_pair φp φm; have s2 := sum_pair φm φp
    simp only [pt,sum_add_distrib,s1,s2,cm]; ring
  have err : ∑ x,Ψ x*(label (composition f fun _ => g) (Φ x)-p (joint x))≤ε*(2*(A*B)) := by
    have k (x : Bool → Cube κ) : Ψ x*(label (composition f fun _ => g) (Φ x)-p (joint x)) ≤
        ε*(abs (φp (x true))*abs (φm (x false))+abs (φm (x true))*abs (φp (x false))) := by
      by_cases t : Ψ x=0
      · rw [t,zero_mul]; positivity
      have lg : ∃ w,composition f (fun _ => g) (Φ x)=some w := by
        by_cases t1 : φp (x true)*φm (x false)=0
        · have t2 : φm (x true)*φp (x false)≠0 := by intro k; apply t; simp [Ψ,t1,k]
          refine ⟨false,legal x false ?_ (show g (x false)=some true from ?_)⟩
          · by_contra k; apply t2; simp [φm,k]
          · by_contra k; apply t2; simp [φp,k]
        · refine ⟨true,legal x true ?_ (show g (x false)=some false from ?_)⟩
          · by_contra k; apply t1; simp [φp,k]
          · by_contra k; apply t1; simp [φm,k]
      obtain ⟨w,hw⟩ := lg
      have b := eP _ _ hw
      rw [← (label_ne hw).1,abs_sub_comm] at b
      calc
        _ ≤ abs (Ψ x)*abs (label (composition f fun _ => g) (Φ x)-p (joint x)) := by
          rw [← abs_mul]; exact le_abs_self _
        _ ≤ abs (Ψ x)*ε := mul_le_mul_of_nonneg_left b (abs_nonneg _)
        _ ≤ (abs (φp (x true))*abs (φm (x false))+abs (φm (x true))*abs (φp (x false)))*ε := by
          apply mul_le_mul_of_nonneg_right _ e; simp only [Ψ]
          rw [← abs_mul,← abs_mul]; exact abs_sub _ _
        _ = _ := mul_comm ..
    apply (sum_le_sum fun x _ => k x).trans
    have s1 := sum_pair (fun y => abs (φp y)) (fun y => abs (φm y))
    have s2 := sum_pair (fun y => abs (φm y)) (fun y => abs (φp y))
    rw [← mul_sum,sum_add_distrib,s1,s2]; apply le_of_eq; ring
  have sub : ∑ x,Ψ x*label (composition f fun _ => g) (Φ x) =
      ∑ x,Ψ x*(label (composition f fun _ => g) (Φ x)-p (joint x))+∑ x,Ψ x*p (joint x) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro x _; ring
  rw [corr,orth,add_zero] at sub
  have lt : s*(A+B)<2*c := by rw [← nrm,← lab]; exact cχ
  have AB : 0≤A := sum_nonneg fun _ _ => abs_nonneg _
  have BB : 0≤B := sum_nonneg fun _ _ => abs_nonneg _
  have sq : (s*(A+B))^2<(2*c)^2 := pow_lt_pow_left₀ lt (by positivity) (by norm_num)
  have h1 : ε*(A+B)^2<4*c^2 := by
    have k : (s*(A+B))^2=s^2*(A+B)^2 := by ring
    rw [k,ss] at sq; linarith
  nlinarith [mul_nonneg e (sq_nonneg (A-B))]

/-- `u(g) ≤ 9·u_{1/√3}(g)`, by two cubic steps. -/
theorem ninth (g : Promise (Cube κ)) :
    udeg (ordinary κ) g (1/3)≤9*udeg (ordinary κ) g (Real.sqrt (1/3)) := by
  set s := Real.sqrt (1/3)
  have s0 : 0≤s := Real.sqrt_nonneg _
  have ss : s^2=1/3 := Real.sq_sqrt (by norm_num)
  have s35 : s≤3/5 := by nlinarith
  obtain ⟨p,hp,ep⟩ := udeg_spec (ordinary κ) g s0
  apply udeg_le
  refine ⟨((iter_deg (hp.div (1+s)) 2).smul (4/3)).mono (le_of_eq (by ring)),fun z w h => ?_⟩
  have a := abs_le.mp (ep z w h)
  have q : 0<1+s := by linarith
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false] at a ⊢
  · have l : 1/4≤-(p z/(1+s)) := by rw [← neg_div,le_div_iff₀ q]; linarith
    have u : -(p z/(1+s))≤1 := by rw [← neg_div,div_le_one q]; linarith
    have j := boost_two l u
    have n := abs_le.mp (preserves (show |-(p z/(1+s))|≤1 by rw [abs_le]; constructor <;> linarith) 2)
    rw [odd] at j n; rw [abs_le]; constructor <;> linarith
  · have l : 1/4≤p z/(1+s) := by rw [le_div_iff₀ q]; linarith
    have u : p z/(1+s)≤1 := by rw [div_le_one q]; linarith
    have j := boost_two l u
    have n := abs_le.mp (preserves (show |p z/(1+s)|≤1 by rw [abs_le]; constructor <;> linarith) 2)
    rw [abs_le]; constructor <;> linarith

/-- Proposition 14(2): the three lower bounds, and `u(g) ≤ 9·u(f∘g)`. -/
theorem unbounded_lower (f : Promise (Cube ι)) (g : Promise (Cube κ)) (nf : Nonconstant f)
    (ng : Nonconstant g) (e : 0≤ε) :
    udeg (ordinary ι) f ε≤udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε ∧
    udeg (ordinary κ) g (Real.sqrt ε)≤udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε ∧
    udeg (ordinary ι) f ε*sdeg (ordinary κ) g≤udeg (blocks fun _ : ι => κ) (composition f fun _ => g) ε :=
  ⟨outer_lower f g ng e,inner_lower f g nf ng e,sign_lower f g e⟩

theorem inner_ninth (f : Promise (Cube ι)) (g : Promise (Cube κ)) (nf : Nonconstant f)
    (ng : Nonconstant g) :
    udeg (ordinary κ) g (1/3)≤9*udeg (blocks fun _ : ι => κ) (composition f fun _ => g) (1/3) :=
  (ninth g).trans (Nat.mul_le_mul_left _ (inner_lower f g nf ng (by norm_num)))

#print axioms unbounded_lower
#print axioms inner_ninth
end Lower

end
end PartialComposition.Unbounded
