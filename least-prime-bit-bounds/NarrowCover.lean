module
public import NarrowCoverThin

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget AdaptiveDivisorBounds
open scoped Classical
variable {A m W k r w T : ℕ}

namespace Cover

lemma geometry {I J : Finset (Fin m)} {z : Input m} {U : Finset (Bits I)} {V : Finset (Bits J)}
    {Q : Finset (Input m)} {M : ℝ} (hd : Disjoint I J) (hm : (m:ℝ)*unit A k ≤ M)
    (hu : M ≤ m*(rate A k)^2) (ha : M/2 ≤ I.card) (ha' : (I.card:ℝ) ≤ 3*M/2)
    (hb : M/2 ≤ J.card) (hb' : (J.card:ℝ) ≤ 3*M/2)
    (hU : threshold A m k I.card ≤ U.card) (hV : threshold A m k J.card ≤ V.card)
    (eq : Q = (U ×ˢ V).image (fun p => box I J z p.1 p.2)) : NarrowRectangle A k Q := by
  have hi : size A m k ≤ (I.card:ℝ) := by unfold size; unfold unit at hm; linarith
  have hj : size A m k ≤ (J.card:ℝ) := by unfold size; unfold unit at hm; linarith
  have ij : I.card ≤ 3*J.card := by exact_mod_cast (show (I.card:ℝ) ≤ 3*J.card by linarith)
  have ji : J.card ≤ 3*I.card := by exact_mod_cast (show (J.card:ℝ) ≤ 3*I.card by linarith)
  rcases le_total I.card J.card with h|h
  · exact ⟨I,J,z,U,V,hd,hi,h,ji,by linarith,(threshold_le hi (by omega)).trans hU,
      (threshold_le hi ji).trans hV,eq⟩
  refine ⟨J,I,z,V,U,hd.symm,hj,h,ij,by linarith,(threshold_le hj (by omega)).trans hV,
    (threshold_le hj ij).trans hU,?_⟩
  have swap (u : Bits I) (v : Bits J) : box I J z u v = box J I z v u := by
    funext j
    by_cases he : j ∈ I
    · simp [box,he,disjoint_left.mp hd he]
    · simp [box,he]
  rw [eq]; ext y; simp only [mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨u,v,⟨hu,hv⟩,rfl⟩; exact ⟨v,u,⟨hv,hu⟩,(swap u v).symm⟩
  · rintro ⟨v,u,⟨hv,hu⟩,rfl⟩; exact ⟨u,v,⟨hu,hv⟩,swap u v⟩

lemma extract (F : Forest m r w) (X : Finset (Input m)) (hA : 100 ≤ A) (hk : 8 ≤ k)
    (hm : 0 < m) (hw : 100*(k:ℝ)*w ≤ m*unit A k) (ht : 2*(r*w)+m ≤ 2*(k*m))
    (hX : ∀ x ∈ X, F.Pass x) :
    ∃ R : Finset (Finset (Input m)),
      (X.card:ℝ) ≤ 8*(X ∩ R.biUnion id).card + 16*k*loss A m k ∧
      (∀ x, (R.filter (x ∈ ·)).card ≤ 1) ∧
      ∀ Q ∈ R, (∀ x ∈ Q, F.Pass x) ∧ NarrowRectangle A k Q := by
  obtain ⟨i,hi,c,hc⟩ := choose_paint F X hA hk hm hw ht
  let S := X.filter (Retained F A k i c)
  let bad := fun b => S.filter (Thin F A k c b)
  let live := S \ (bad false ∪ bad true)
  let R := live.image (F.body c)
  refine ⟨R,?_,?_,?_⟩
  · have lo : live ⊆ X ∩ R.biUnion id := by
      intro x hx
      have h := (mem_filter.mp (mem_sdiff.mp hx).1).1
      exact mem_inter.mpr ⟨h,mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,F.mem_body (hX x h) c⟩⟩
    have bound (b) : ((bad b).card:ℝ) ≤ k*loss A m k := by
      apply thin_bound F (c:=c) (b:=b) (i:=i) _ hA hk
      intro x hx
      obtain ⟨hs,hb⟩ := mem_filter.mp hx
      obtain ⟨h,hg⟩ := mem_filter.mp hs
      exact ⟨hX _ h,hb,hg⟩
    have hcard : (X.card:ℝ) ≤ 8*((X ∩ R.biUnion id).card + ((bad false).card:ℝ) + (bad true).card) := by
      have hs : S.card ≤ (X ∩ R.biUnion id).card + (bad false).card + (bad true).card := by
        have h₁ := card_le_card lo
        have h₂ := card_union_le (bad false) (bad true)
        have h₃ : S.card ≤ live.card + (bad false ∪ bad true).card := card_le_card_sdiff_add_card
        omega
      exact_mod_cast hc.trans (Nat.mul_le_mul_left 8 hs)
    linarith only [hcard,bound true,bound false]
  · intro x; apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    exact F.shared x xa xb
  · intro Q hQ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    obtain ⟨hs,hb⟩ := mem_sdiff.mp hx
    obtain ⟨_,l,hp,hr⟩ := mem_filter.mp hs
    have bound : term (F.deg x) (prob A k i) l ≤ (m:ℝ)*(rate A k)^2 := by
      have hn : freq (F.deg x) l ≤ m := by
        unfold freq; exact_mod_cast (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))
      obtain ⟨hz,hu⟩ := prob_range hA hk i
      have he := pow_le_pow_of_le_one hz (by linarith) hp.pos
      rw [pow_one] at he
      exact mul_le_mul hn (he.trans (prob_bounds hA hk hi).2) (pow_nonneg hz _) (by positivity)
    obtain ⟨a,a',_⟩ := sizes F hA hk hp hr false
    obtain ⟨b,b',_⟩ := sizes F hA hk hp hr true
    have low (d) : threshold A m k (F.core c d x).card ≤ (F.leg c d x).card := by
      by_contra! h; apply hb
      cases d
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
    exact ⟨fun y hy => (mem_filter.mp hy).2.1,
      geometry (F.disjoint x c) hp.large bound a a' b b' (low _) (low _) (F.rectangle x c)⟩

lemma budget (hA : 100 ≤ A) (hk : 8 ≤ k) (ht : T+2*m ≤ k*m) (hm : Large A m k) :
    0 < m ∧ 0 < rounds A k ∧ ∃ w : ℕ, m+T ≤ rounds A k*w ∧
    2*(rounds A k*w)+m ≤ 2*(k*m) ∧ 100*(k:ℝ)*w ≤ m*unit A k := by
  let u := unit A k
  have hu : 0 < u := unit_pos hk
  have hu' : u ≤ 1/2^40 := unit_tiny hA hk
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hm' : (k:ℝ)^2 ≤ m*u^2 := by
    unfold u unit; rw [← pow_mul,show 2*k^2*2 = 4*k^2 by ring]; exact hm
  have hmp : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_left ((sq_pos_of_pos hk0).trans_le hm') (sq_nonneg _))
  let r := ⌈100*(k:ℝ)^2/u⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr' : 0 < (r:ℝ) := by positivity
  let w := ⌈((m:ℝ)+T)/r⌉₊
  have h₁ : 100*(k:ℝ)^2 ≤ r*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have h₂ : (r:ℝ)*u ≤ 101*(k:ℝ)^2 := by
    have hl : (r:ℝ)-1 ≤ 100*(k:ℝ)^2/u := by
      unfold r; linarith [Nat.ceil_lt_add_one (show 0 ≤ 100*(k:ℝ)^2/u by positivity)]
    nlinarith [(le_div_iff₀ hu).mp hl]
  have bound : 2*(r:ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [h₂,hm',mul_le_mul_of_nonneg_left hu' (show 0 ≤ (m:ℝ)*u by positivity),
      show 0 ≤ (m:ℝ)*u by positivity]
  have h₃ : (w:ℝ)-1 ≤ ((m:ℝ)+T)/r := by
    unfold w; linarith [Nat.ceil_lt_add_one (show 0 ≤ ((m:ℝ)+T)/r by positivity)]
  have total : 2*(r*w)+m ≤ 2*(k*m) := by
    have ht' : (T:ℝ)+2*m ≤ k*m := by exact_mod_cast ht
    exact_mod_cast (show 2*((r:ℝ)*w)+m ≤ k*m*2 by linarith [(le_div_iff₀ hr').mp h₃]).trans_eq (mul_comm _ _)
  refine ⟨hmp,hr,w,?_,total,?_⟩
  · rw [mul_comm]
    exact_mod_cast (show (m:ℝ)+T ≤ w*r from (div_le_iff₀ hr').mp (Nat.le_ceil _))
  · apply le_of_mul_le_mul_left _ hr'
    have hle : (r:ℝ)*w ≤ k*m := by exact_mod_cast (show r*w ≤ k*m by omega)
    change (r:ℝ)*(100*k*w) ≤ r*(m*u)
    linarith only [mul_le_mul_of_nonneg_left hle hk0.le,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) m)]
end Cover

set_option maxHeartbeats 800000 in
/-- Lemma 3. There is only one partition per accepting state sequence. The
winning multiplicity is charged in the leg loss, not in the overlap. -/
theorem narrow_cover (P : BP m W) (H : Finset (Input m)) (hsub : H ⊆ P.accepted T)
    (hA : 100 ≤ A) (hk : 8 ≤ k) (ht : T+2*m ≤ k*m) (hm : Large A m k)
    (hH : 32*k*(2:ℝ)^m*(2:ℝ)^(-2*size A m k/4096) ≤ H.card)
    (hW : (W:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096)) :
    ∃ R : Finset (Finset (Input m)), H.card ≤ 16*(H ∩ R.biUnion id).card ∧
      (∀ x, (R.filter (x ∈ ·)).card ≤ 1) ∧ ∀ S ∈ R, S ⊆ P.accepted T ∧ NarrowRectangle A k S := by
  obtain ⟨mp,hr,w,fit,htotal,hw⟩ := Cover.budget hA hk ht hm
  let I := Fin (rounds A k) → Fin W
  let F := fun v : I => P.forest T w v fit
  let tag := fun x => P.cuts (r:=rounds A k) T w x
  let fiber := fun (X : Finset (Input m)) i => X.filter (fun x => tag x = i)
  have sets (i : I) := Cover.extract (F i) (fiber H i) hA hk mp hw htotal (by
    intro x hx
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    exact (P.forest_exact hr fit i x).mpr ⟨eq.symm,hsub hx⟩)
  choose R bound single valid using sets
  let U := univ.biUnion R
  have pass (i : I) (Q) (hQ : Q ∈ R i) (x) (hx : x ∈ Q) : i = tag x ∧ x ∈ P.accepted T :=
    (P.forest_exact hr fit i x).mp ((valid i Q hQ).1 x hx)
  refine ⟨U,?_,?_,?_⟩
  · let X := H ∩ U.biUnion id
    let δ := 16*k*Cover.loss A m k
    have le (i : I) : ((fiber H i).card:ℝ) ≤ 8*(fiber X i).card + δ := by
      apply (bound i).trans; refine add_le_add ?_ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Nat.cast_le.mpr; apply card_le_card
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨Q,hQ,hxQ⟩ := mem_biUnion.mp hx'
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨Q,mem_biUnion.mpr ⟨i,mem_univ _,hQ⟩,hxQ⟩⟩,he⟩
    have eq (Y) : ∑ i, ((fiber Y i).card:ℝ) = Y.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=tag) (fun _ _ => mem_univ _)).symm
    have hh := sum_le_sum (s:=univ) fun i _ => le i
    rw [sum_add_distrib,← mul_sum,eq,eq,sum_const,nsmul_eq_mul] at hh
    have hδ : 2*((univ : Finset I).card:ℝ) * δ ≤ H.card := by
      simp only [card_univ,I,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      have hn : 0 ≤ δ := by unfold δ Cover.loss; positivity
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 2)) hn).trans
      apply le_trans _ hH
      unfold δ Cover.loss
      rw [show -2*size A m k/4096 = size A m k/4096 + -3*size A m k/4096 by ring,
        Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact le_of_eq (by ring)
    exact_mod_cast (show (H.card:ℝ) ≤ 16*X.card by linarith only [hh,hδ])
  · intro x; apply le_trans _ (single (tag x) x); apply card_le_card
    intro Q hQ
    obtain ⟨hQ,hx⟩ := mem_filter.mp hQ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hQ
    exact mem_filter.mpr ⟨(pass i Q hi x hx).1 ▸ hi,hx⟩
  · intro Q hQ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hQ
    exact ⟨fun x hx => (pass _ _ hi x hx).2,(valid _ _ hi).2⟩

/-- Uniformly in the allowed scales, any fixed positive constant in the
manuscript's density assumption (n = m+3) suffices for `narrow_cover`. -/
lemma narrow_cover_density {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ {A k}, 8 ≤ k → Large A m k →
      32*k*(2:ℝ)^m*(2:ℝ)^(-2*size A m k/4096) ≤
        c*(2:ℝ)^m*(2:ℝ)^(-size A m k/4096)/((m:ℝ)+3) := by
  let B : ℝ := 128*24576^3/c
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Filter.eventually_ge_atTop (B^2+1))]
    with m hm
  change B^2+1 ≤ (m:ℝ) at hm
  intro A k hk hL
  let s := size A m k
  have kp : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hr := Cover.rate_positive (A:=A) hk
  have sp : 0 ≤ s := by unfold s size; positivity
  have mp : (1:ℝ) ≤ m := by linarith [sq_nonneg B]
  have hs : (m:ℝ)*k^2 ≤ 4*s^2 := by
    unfold Large at hL
    rw [show 4*k^2 = 2*k^2*2 by ring,pow_mul] at hL
    unfold s size
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) m)]
  have small : 32*(k:ℝ)*(m+3) ≤ 128*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left mp (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left kp (show 0 ≤ (m:ℝ)*k by positivity),hs,sq_nonneg s]
  have big : 128*24576^3 ≤ s*c := by
    apply (div_le_iff₀ hc).mp
    apply le_of_sq_le_sq _ sp
    change B^2 ≤ s^2
    linarith only [hm,hs,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) kp 2)
      (Nat.cast_nonneg (α:=ℝ) m),mp]
  have he : (s/24576)^3 ≤ (2:ℝ)^(s/4096) := by
    apply (pow_le_pow_left₀ (by positivity) (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp (s/24576))) 3).trans
    rw [← exp_nat_mul,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left half_le_log_two sp]
  have h : 32*(k:ℝ)*(m+3) ≤ c*(2:ℝ)^(s/4096) := by
    linarith only [small,mul_le_mul_of_nonneg_right big (sq_nonneg s),mul_le_mul_of_nonneg_left he hc.le]
  rw [le_div_iff₀ (by positivity),show -size A m k/4096 = s/4096 + -2*s/4096 by unfold s; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  change 32*k*(2:ℝ)^m*(2:ℝ)^(-2*s/4096)*(m+3) ≤ _
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^m*(2:ℝ)^(-2*s/4096) by positivity)]

#print axioms narrow_cover_density
#print axioms narrow_cover
end LeastPrimeBitBounds.Narrow
