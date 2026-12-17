module
public import AdaptiveVariance
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical
variable {m r w k l : ℕ}

def restrictBits (A : Finset (Fin m)) (x : Input m) : Bits A := fun i => x i

def stem (A : Finset (Fin m)) (x y : Input m) := ∀ i ∉ A, y i = x i

lemma stem_count (A : Finset (Fin m)) (x : Input m) :
    2^A.card ≤ (univ.filter (stem A x)).card := by
  let f : Bits A → Input m := fun u => box A ∅ x u (fun _ => false)
  have e (u : Bits A) : restrictBits A (f u) = u := by ext i; simp [restrictBits,f,box]
  have inj : Function.Injective f := Function.LeftInverse.injective e
  have sub : univ.image f ⊆ univ.filter (stem A x) := by
    intro y hy; obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [f,box,hi]⟩
  simpa [card_image_of_injective _ inj,Bits,Fintype.card_fun] using card_le_card sub

namespace Forest
variable (F : Forest m r w) {c : Paint r} {b : Bool} {x y : Input m}

def Pass (x : Input m) := ∀ j, F.pass x j

def pair (c : Paint r) (x : Input m) := F.core c false x ∪ F.core c true x

def body (c : Paint r) (x : Input m) := univ.filter fun y =>
  F.Pass y ∧ (∀ b, F.core c b y = F.core c b x) ∧ stem (F.pair c x) x y

def leg (c : Paint r) (b : Bool) (x : Input m) :=
  (F.body c x).image (restrictBits (F.core c b x))

lemma mem_body (hx : F.Pass x) (c : Paint r) : x ∈ F.body c x :=
  mem_filter.mpr ⟨mem_univ _,hx,fun _ => rfl,fun _ _ => rfl⟩

lemma body_eq (hc : ∀ b, F.core c b y = F.core c b x) (hs : stem (F.pair c x) x y) :
    F.body c y = F.body c x := by
  have eq : F.pair c y = F.pair c x := by simp [pair,hc]
  have he (z) : stem (F.pair c x) y z ↔ stem (F.pair c x) x z := by
    unfold stem; exact forall_congr' fun i => forall_congr' fun hi => by rw [hs i hi]
  simp only [body,hc,eq,he]

lemma shared (z : Input m) (hx : z ∈ F.body c x) (hy : z ∈ F.body c y) :
    F.body c x = F.body c y := by
  obtain ⟨_,_,hc,hs⟩ := mem_filter.mp hx
  obtain ⟨_,_,hc',hs'⟩ := mem_filter.mp hy
  exact (F.body_eq hc hs).symm.trans (F.body_eq hc' hs')

lemma disjoint (x : Input m) (c : Paint r) : Disjoint (F.core c false x) (F.core c true x) := by
  apply disjoint_left.mpr; intro i hi hi'
  obtain ⟨j,hj⟩ := card_pos.mp (F.readers_pos x i)
  exact Bool.false_ne_true (Option.some.inj (((mem_filter.mp hi).2 j hj).symm.trans ((mem_filter.mp hi').2 j hj)))

lemma keep (hs : stem (F.core c b x) x y) {j : Fin r} (hj : c j ≠ some b) :
    F.read y j = F.read x j ∧ (F.pass y j ↔ F.pass x j) := by
  apply F.transfer
  intro i hi; exact hs i (fun h => hj ((mem_filter.mp h).2 j (mem_filter.mpr ⟨mem_univ _,hi⟩)))

lemma core_eq (hs : stem (F.core c b x) x y) : F.core c b y = F.core c b x := by
  ext i
  simp only [core,mem_filter,mem_univ,true_and,allRead,readers]
  constructor <;> intro h j hj <;> by_contra he
  · exact he (h j (by rwa [(F.keep hs he).1]))
  · rw [(F.keep hs he).1] at hj; exact he (h j hj)

lemma decode (hs : stem (F.core c b x) x y)
    (he : F.errors c (!b) x l = F.errors c (!b) y l) :
    F.core c (!b) y = F.core c (!b) x := by
  ext i
  have eq : outside c (!b) (F.readers x i) = outside c (!b) (F.readers y i) := by
    ext j
    simp only [outside,readers,mem_filter,mem_univ,true_and,Bool.not_not]
    by_cases hj : c j = some b
    · simp [hj]
    · rw [(F.keep hs hj).1]
  have hm := Finset.ext_iff.mp he i
  replace hm := (and_iff_right (mem_univ i)).symm.trans
    ((mem_filter.symm.trans (hm.trans mem_filter)).trans (and_iff_right (mem_univ i)))
  simp only [core,mem_filter,mem_univ,true_and,mistake,predict,eq] at hm ⊢
  tauto

lemma rectangle (x : Input m) (c : Paint r) : F.body c x =
    (F.leg c false x ×ˢ F.leg c true x).image
      (fun p => box (F.core c false x) (F.core c true x) x p.1 p.2) := by
  let A := F.core c false x
  let B := F.core c true x
  ext z
  constructor
  · intro hz
    have hs := (mem_filter.mp hz).2.2.2
    refine mem_image.mpr ⟨(restrictBits A z,restrictBits B z),mem_product.mpr
      ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,?_⟩
    funext i
    by_cases ha : i ∈ A
    · simp [box,restrictBits,ha,A] at *
    by_cases hb : i ∈ B
    · simp [box,restrictBits,ha,hb,A,B] at *
    change box A B x _ _ i = _
    simp [box,ha,hb,hs i (by simp [pair,← show A = F.core c false x from rfl,
      ← show B = F.core c true x from rfl,ha,hb])]
  · intro hit
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hit
    obtain ⟨hu,hv⟩ := mem_product.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨_,py,cy,sy⟩ := mem_filter.mp hy
    obtain ⟨_,pz,cz,sz⟩ := mem_filter.mp hz
    let t := box A B x (restrictBits A y) (restrictBits B z)
    have ty : stem (F.core c true y) y t := by
      rw [cy]; intro i hi
      change i ∉ B at hi
      by_cases ha : i ∈ A
      · simp [t,box,restrictBits,ha]
      rw [sy i (show i ∉ A ∪ B by simp [ha,hi])]; simp [t,box,ha,hi]
    have tz : stem (F.core c false z) z t := by
      rw [cz]; intro i hi
      change i ∉ A at hi
      by_cases hb : i ∈ B
      · simp [t,box,restrictBits,hb,hi]
      rw [sz i (show i ∉ A ∪ B by simp [hi,hb])]; simp [t,box,hb,hi]
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · intro j
      by_cases h : c j = some true
      · exact (F.keep tz (j:=j) (by simp [h])).2.mpr (pz j)
      · exact (F.keep ty h).2.mpr (py j)
    · intro b; cases b
      · exact (F.core_eq tz).trans (cz false)
      · exact (F.core_eq ty).trans (cy true)
    · intro i hi
      simp only [pair,mem_union,not_or] at hi
      simp [box,hi]

lemma sizes (hk : 8 ≤ k) (h : Peak (F.deg x) k l) (hc : F.Regular k l c x) (b : Bool) :
    let M := mass (F.deg x) k l
    M/2 ≤ ((F.core c b x).card:ℝ) ∧ ((F.core c b x).card:ℝ) ≤ 2*M ∧
      (F.errors c (!b) x l).card ≤ 2048*(k:ℝ)*q k*(F.core c b x).card := by
  let S := (F.core c b x).filter fun i => F.deg x i = l
  have se : F.mainSize c b x l = (S.card:ℝ) := by
    simp only [mainSize,flag,sum_boole,S,core,filter_filter,and_comm]
  have sub : F.core c b x ⊆ S ∪ F.errors c b x l := by
    intro i hi
    by_cases z : F.deg x i = l
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,z⟩)
    apply mem_union_right; refine mem_filter.mpr ⟨mem_univ _,fun e => z ?_⟩
    have hh := (mem_filter.mp hi).2
    have eq : outside c b (F.readers x i) = F.readers x i := filter_true_of_mem (fun j hj => by simp [hh j hj])
    simpa [eq,deg] using (e.mp hh).1
  obtain ⟨h₁,h₂,h₃⟩ := hc b
  rw [se] at h₁ h₂
  have lo := h₁.trans (Nat.cast_le.mpr (show S.card ≤ (F.core c b x).card from card_filter_le _ _))
  refine ⟨lo,?_,?_⟩
  · have he : ((F.core c b x).card:ℝ) ≤ S.card + ((F.errors c b x l).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    have hn : 0 ≤ mass (F.deg x) k l := (mul_nonneg (Nat.cast_nonneg m) (rate_pos hk).le).trans h.large
    linarith only [he,h₂,h₃,hn,mul_le_mul_of_nonneg_right (kq_bound hk) hn]
  · apply (hc (!b)).2.2.trans
    linarith only [mul_le_mul_of_nonneg_left lo (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (q_pos hk).le)]
end Forest
end AdaptiveDivisorBounds
