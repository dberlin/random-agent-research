module
public import AdaptiveCuts
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical
variable {m W r w k l T : ℕ}

def Rectangle (k : ℕ) (Q : Finset (Input m)) :=
  ∃ (A B : Finset (Fin m)) (z : Input m) (U : Finset (Bits A)) (V : Finset (Bits B)),
    Disjoint A B ∧ s0 m k ≤ (A.card:ℝ) ∧ A.card ≤ B.card ∧ B.card ≤ 4*A.card ∧
    (B.card:ℝ) ≤ 2*m*(q k)^2 ∧ side A.card ≤ U.card ∧ side B.card ≤ V.card ∧
    Q = (U ×ˢ V).image (fun p => box A B z p.1 p.2)

lemma make_rectangle {A B : Finset (Fin m)} {z : Input m} {U : Finset (Bits A)} {V : Finset (Bits B)}
    {Q : Finset (Input m)} {M : ℝ} (hd : Disjoint A B) (hm : (m:ℝ)*unitRate k ≤ M)
    (hu : M ≤ m*(q k)^2) (ha : M/2 ≤ A.card) (ha' : (A.card:ℝ) ≤ 2*M)
    (hb : M/2 ≤ B.card) (hb' : (B.card:ℝ) ≤ 2*M)
    (hU : side A.card ≤ U.card) (hV : side B.card ≤ V.card)
    (eq : Q = (U ×ˢ V).image (fun p => box A B z p.1 p.2)) : Rectangle k Q := by
  rcases le_total A.card B.card with h|h
  · exact ⟨A,B,z,U,V,hd,by unfold s0; linarith,h,by exact_mod_cast (show (B.card:ℝ) ≤ 4*A.card by linarith),
      by linarith,hU,hV,eq⟩
  refine ⟨B,A,z,V,U,hd.symm,by unfold s0; linarith,h,by exact_mod_cast (show (A.card:ℝ) ≤ 4*B.card by linarith),
    by linarith,hV,hU,?_⟩
  have swap (u : Bits A) (v : Bits B) : box A B z u v = box B A z v u := by
    funext i
    by_cases hi : i ∈ A
    · simp [box,hi,disjoint_left.mp hd hi]
    · simp [box,hi]
  rw [eq]; ext y; simp only [mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨u,v,⟨hu,hv⟩,rfl⟩; exact ⟨v,u,⟨hv,hu⟩,(swap u v).symm⟩
  · rintro ⟨v,u,⟨hv,hu⟩,rfl⟩; exact ⟨u,v,⟨hu,hv⟩,swap u v⟩

lemma Forest.extract (F : Forest m r w) (X : Finset (Input m)) (hk : 8 ≤ k) (hl : l < k)
    (hm : 0 < m) (hw : 128*(k:ℝ)*w ≤ m*unitRate k)
    (hX : ∀ x ∈ X, F.Pass x ∧ Peak (F.deg x) k l) :
    ∃ R : Finset (Finset (Input m)),
      3*(X.card:ℝ) ≤ 4*(X ∩ R.biUnion id).card + 8*((2:ℝ)^m * exp (-(s0 m k / 2048))) ∧
      (∀ x, (R.filter (x ∈ ·)).card ≤ 1) ∧
      ∀ Q ∈ R, (∀ x ∈ Q, F.Pass x) ∧ Rectangle k Q := by
  obtain ⟨c,hc⟩ := F.choose_paint X hk hl hm hw (fun x hx => (hX x hx).2)
  let S := X.filter (F.Regular k l c)
  let bad := fun b => S.filter (F.Thin c b)
  let live := S \ (bad false ∪ bad true)
  let R := live.image (F.body c)
  refine ⟨R,?_,?_,?_⟩
  · have lo : live ⊆ X ∩ R.biUnion id := by
      intro x hx
      have h := (mem_filter.mp (mem_sdiff.mp hx).1).1
      exact mem_inter.mpr ⟨h,mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,F.mem_body (hX x h).1 c⟩⟩
    have loss (b) : ((bad b).card:ℝ) ≤ (2:ℝ)^m * exp (-(s0 m k / 2048)) := by
      apply F.thin_bound (c:=c) (b:=b) (l:=l) _ hk
      intro x hx
      obtain ⟨hs,ht⟩ := mem_filter.mp hx
      obtain ⟨h,hg⟩ := mem_filter.mp hs
      exact ⟨(hX _ h).1,ht,(hX _ h).2,hg⟩
    have hcard : 3*(X.card:ℝ) ≤ 4*((X ∩ R.biUnion id).card + ((bad false).card:ℝ) + (bad true).card) := by
      have hs : S.card ≤ (X ∩ R.biUnion id).card + (bad false).card + (bad true).card := by
        have h₁ := card_le_card lo
        have h₂ := card_union_le (bad false) (bad true)
        have h₃ : S.card ≤ live.card + (bad false ∪ bad true).card := by
          apply le_trans _ (card_union_le _ _)
          apply card_le_card; intro x hx
          by_cases e : x ∈ bad false ∪ bad true
          · exact mem_union_right _ e
          exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
        omega
      exact_mod_cast hc.trans (Nat.mul_le_mul_left 4 hs)
    linarith only [hcard,loss true,loss false]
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
    obtain ⟨hx',hr⟩ := mem_filter.mp hs
    have hp := (hX _ hx').2
    have bound : mass (F.deg x) k l ≤ (m:ℝ)*(q k)^2 := by
      unfold mass
      have hn : freq (F.deg x) l ≤ m := by
        unfold freq; exact_mod_cast (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))
      have hu := bias_le hk hl
      have hz : 0 ≤ bias k l := pow_nonneg (q_pos hk).le _
      have he := pow_le_pow_of_le_one hz (hu.trans (pow_le_one₀ (q_pos hk).le (q_le hk))) hp.pos
      rw [pow_one] at he
      exact mul_le_mul hn (he.trans hu) (pow_nonneg hz _) (by positivity)
    obtain ⟨a,a',_⟩ := F.sizes hk hp hr false
    obtain ⟨b,b',_⟩ := F.sizes hk hp hr true
    have low (d) : side (F.core c d x).card ≤ (F.leg c d x).card := by
      by_contra! h; apply hb
      cases d
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
    exact ⟨fun y hy => (mem_filter.mp hy).2.1,
      make_rectangle (F.disjoint x c) hp.large bound a a' b b' (low _) (low _) (F.rectangle x c)⟩

set_option maxHeartbeats 800000 in
theorem marked_cover (P : BP m W) (H : Finset (Input m)) (hsub : H ⊆ P.accepted T)
    (hk : 8 ≤ k) (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hH : (2:ℝ)^m * exp (-s0 m k / 2^16) ≤ H.card)
    (hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) :
    ∃ R : Finset (Finset (Input m)), H.card ≤ 2*(H ∩ R.biUnion id).card ∧
      (∀ x, (R.filter (x ∈ ·)).card ≤ 2*k) ∧ ∀ Q ∈ R, Q ⊆ P.accepted T ∧ Rectangle k Q := by
  have mp := m_pos hk hm
  obtain ⟨r,w,h⟩ := cut_budget hk ht hm (Nat.zero_lt_of_lt P.start.isLt) hW
  let I := (Fin r → Fin W) × Fin k
  let F := fun v : Fin r → Fin W => P.forest T w v h.fit
  let v := fun x => P.cuts (r:=r) T w x
  have ex (x : Input m) : ∃ j : Fin k, Peak ((F (v x)).deg x) k j := by
    let G := F (v x)
    obtain ⟨a,ha⟩ := peak_exists (G.deg x) hk mp (G.readers_pos x)
      ((Nat.add_le_add (Nat.mul_le_mul_left 2 (G.total x)) le_rfl).trans h.total)
    exact ⟨⟨a,ha.small⟩,ha⟩
  choose j hj using ex
  let tag := fun x => ((v x,j x) : I)
  let fiber := fun (X : Finset (Input m)) i => X.filter (fun x => tag x = i)
  have sets (i : I) := (F i.1).extract (fiber H i) hk i.2.isLt mp h.width (by
    intro x hx
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    rw [← eq]
    exact ⟨(P.forest_exact h.pos h.fit (v x) x).mpr ⟨rfl,hsub hx⟩,hj x⟩)
  choose R loss single valid using sets
  let U := univ.biUnion R
  have pass (i : I) (Q) (hQ : Q ∈ R i) (x) (hx : x ∈ Q) : i.1 = v x ∧ x ∈ P.accepted T :=
    (P.forest_exact h.pos h.fit i.1 x).mp ((valid i Q hQ).1 x hx)
  refine ⟨U,?_,?_,?_⟩
  · let X := H ∩ U.biUnion id
    let δ := 8*((2:ℝ)^m * exp (-(s0 m k / 2048)))
    have lt (i : I) : 3*((fiber H i).card:ℝ) ≤ 4*(fiber X i).card + δ := by
      apply (loss i).trans; refine add_le_add ?_ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Nat.cast_le.mpr; apply card_le_card
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨Q,hQ,hxQ⟩ := mem_biUnion.mp hx'
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨Q,mem_biUnion.mpr ⟨i,mem_univ _,hQ⟩,hxQ⟩⟩,he⟩
    have eq (Y) : ∑ i, ((fiber Y i).card:ℝ) = Y.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=tag) (fun _ _ => mem_univ _)).symm
    have hh := sum_le_sum (s:=univ) fun i _ => lt i
    rw [sum_add_distrib,← mul_sum,← mul_sum,eq,eq,sum_const,nsmul_eq_mul] at hh
    have hδ : ((univ : Finset I).card:ℝ) * δ ≤ H.card := by
      simpa [I,Fintype.card_fun,δ] using h.count.trans hH
    exact_mod_cast (show (H.card:ℝ) ≤ 2*X.card by linarith)
  · intro x
    let L := fun j : Fin k => (R (v x,j)).filter (x ∈ ·)
    have sub : U.filter (x ∈ ·) ⊆ univ.biUnion L := by
      intro Q hQ
      obtain ⟨hQ,hx⟩ := mem_filter.mp hQ
      obtain ⟨⟨u,j⟩,_,hu⟩ := mem_biUnion.mp hQ
      have e : u = v x := (pass (u,j) Q hu x hx).1
      subst u; exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hu,hx⟩⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    apply (sum_le_sum (fun j _ => single (v x,j) x)).trans
    simp; omega
  · intro Q hQ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hQ
    exact ⟨fun x hx => (pass _ _ hi x hx).2,(valid _ _ hi).2⟩

#print axioms marked_cover
end AdaptiveDivisorBounds
