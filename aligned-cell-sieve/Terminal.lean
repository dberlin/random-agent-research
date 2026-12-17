import Products
import Mathlib.Data.Nat.Choose.Bounds
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {b N s l h : ℕ} {Y : Input b → Prop} {v : Input b → Word N}

private theorem low_subset {I : Type} (A : Finset I) (f : I → ℝ) (d : ℝ) (hs : s ≤ A.card)
    (hf : ∑ i ∈ A, f i ≤ d * A.card) : ∃ B ⊆ A, B.card = s ∧ ∑ i ∈ B, f i ≤ d*s := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases hs.eq_or_lt with e|e
    · exact ⟨A,Subset.rfl,e.symm,e.symm ▸ hf⟩
    have hn := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨a,ha,hm⟩ := exists_max_image A f hn
    have ee : ((A.erase a).card:ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one ha
    have h' : ∑ i ∈ A.erase a, f i ≤ d * (A.erase a).card := by
      rcases le_total d (f a) with g|g
      · linarith [add_sum_erase A f ha,congrArg (d * ·) ee]
      have h := sum_le_sum (s:=A.erase a) fun i hi => (hm i (mem_erase.mp hi).2).trans g
      simpa [mul_comm] using h
    obtain ⟨B,hb,hc,hd⟩ := ih _ (erase_ssubset ha) (by rw [card_erase_of_mem ha]; omega) h'
    exact ⟨B,hb.trans (erase_subset ..),hc,hd⟩

private theorem sample (p : Chart Y v) {δ : ℝ} (hd : 0 < δ)
    (hD : ∀ x, Y x → ((p.D x).card:ℝ) ≤ δ*p.S.card) (C : Finset (Fin (2*b)))
    (cs : p.S.card ≤ 2*C.card) (hs : s ≤ C.card) (hl : 0 < l) (hd' : 4*δ*s ≤ l) :
    ∃ B ⊆ C, B.card = s ∧ density (fun x => Y x ∧ l < (B ∩ p.D x).card) ≤ density Y / 2 := by
  let f := fun i x => flag (Y x) * flag (i ∈ p.D x)
  have e (A : Finset (Fin (2*b))) (x) : (∑ i ∈ A, f i x) = flag (Y x) * (A ∩ p.D x).card := by
    simp only [f,← mul_sum]; congr 1
    have cast : ((A ∩ p.D x).card:ℝ) = ∑ _ ∈ A.filter (· ∈ p.D x), (1:ℝ) := by
      rw [filter_mem_eq_inter]; simp
    rw [cast,sum_filter]
    apply sum_congr rfl; intro i _; by_cases hi : i ∈ p.D x <;> simp [flag,hi]
  have cost : ∑ i ∈ C, av (f i) ≤ (2*δ*density Y) * C.card := by
    rw [← av_sum]
    have h (x) : ∑ i ∈ C, f i x ≤ (2*δ*C.card)*flag (Y x) := by
      rw [e,mul_comm (flag _)]
      by_cases h : Y x
      · apply mul_le_mul_of_nonneg_right _ (flag_nn _)
        refine (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ((hD x h).trans ?_)
        rw [mul_comm 2 δ,mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast cs) hd.le
      simp [flag,h]
    exact (av_mono h).trans_eq (by rw [av_mul,density]; ring)
  obtain ⟨B,hb,hs',hc⟩ := low_subset C _ _ hs cost
  refine ⟨B,hb,hs',?_⟩
  have pt (x) : (l:ℝ) * flag (Y x ∧ l < (B ∩ p.D x).card) ≤ ∑ i ∈ B, f i x := by
    rw [e]
    by_cases hx : Y x ∧ l < (B ∩ p.D x).card
    · rw [show flag (Y x ∧ l < (B ∩ p.D x).card) = 1 by simp [flag,hx],
        show flag (Y x) = 1 by simp [flag,hx.1],mul_one,one_mul]
      exact Nat.cast_le.mpr hx.2.le
    rw [show flag (Y x ∧ l < (B ∩ p.D x).card) = 0 by simp [flag,hx],mul_zero]
    exact mul_nonneg (flag_nn _) (by positivity)
  have h := av_mono pt
  rw [av_mul,av_sum B f] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hl : (0:ℝ)<l)
  have hp : 0 ≤ density Y := av_nonneg fun _ => flag_nn _
  apply (h.trans hc).trans
  linarith only [mul_le_mul_of_nonneg_right hd' hp]

def eraseMask (T : Finset (Fin b)) (z : Mask b) : Mask b := fun i => if i ∈ T then none else z i

private theorem survives {R : ℝ} (hr : 0 < R) (z : Mask b) (T : Finset (Fin b))
    (ht : (T.card:ℝ) ≤ R) (q : Word b) (h : Hit R z q) :
    0 < size (eraseMask T z) ∧ √(R * size (eraseMask T z)) ≤ score (eraseMask T z) q := by
  have sz : size (eraseMask T z) ≤ size z := by
    apply Nat.cast_le.mpr; apply card_le_card; intro i hi
    simp [active,eraseMask] at hi ⊢; grind
  have hs : score z q - score (eraseMask T z) q ≤ R := by
    apply le_trans _ ht
    rw [score,score,← sum_sub_distrib]
    have e : (T.card:ℝ) = ∑ i, if i ∈ T then (1:ℝ) else 0 := by simp
    rw [e]; apply sum_le_sum; intro i _
    by_cases hi : i ∈ T
    · simp only [eraseMask,hi,ite_true,entry,zero_mul,sub_zero]
      exact (le_abs_self _).trans (by rw [abs_mul,abs_sign,mul_one]; exact abs_entry _)
    simp [eraseMask,hi]
  obtain ⟨hz,hq⟩ := h
  have bound := hq.trans (score_le _ _)
  have sq := Real.sq_sqrt (mul_nonneg hr.le hz.le)
  have big : 4*R ≤ size z := by
    apply le_of_mul_le_mul_right _ hz
    nlinarith only [sq,pow_le_pow_left₀ (by positivity) bound 2]
  have h1 : R ≤ √(R*size z) := by nlinarith [sqrt_nonneg (R*size z)]
  have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left sz hr.le)
  constructor
  · linarith [score_le (eraseMask T z) q]
  linarith

private theorem extend_mask (Z : Input b → Prop) (S : Finset (Fin b)) (z : Input b → Mask b)
    (he : ∀ x y, Z x → Z y → Off (S.image evenPos) x y → z x = z y) :
    ∃ z' : Input b → Mask b, Unread S z' ∧ ∀ x, Z x → z' x = z x := by
  let key := fun x : Input b => fill (S.image evenPos) x 0
  let K := fun u x => Z x ∧ key x = u
  let f := fun u => if h : ∃ x, K u x then z h.choose else fun _ => none
  refine ⟨fun x => f (key x),?_,?_⟩
  · intro x y h; apply congrArg f; funext i; by_cases hi : i ∈ S.image evenPos
    · simp [key,fill,hi]
    simp [key,fill,hi,h i hi]
  intro x hx
  have h : ∃ y, K (key x) y := ⟨x,hx,rfl⟩
  dsimp only [f]; rw [dite_eq_left h]
  apply he _ _ h.choose_spec.1 hx; intro i hi
  simpa [key,fill,hi] using congrFun h.choose_spec.2 i

structure EndStep (b : ℕ) (u δ R : ℝ) where
  s : ℕ
  l : ℕ
  h : ℕ
  k : ℕ
  params : 0 < k ∧ 0 < l ∧ l ≤ s ∧ 0 < h
  sample : 4*u ≤ k ∧ 2*s*u ≤ b ∧ 4*δ*s ≤ l ∧ s*(k:ℝ) ≤ R
  cost : (2*(b:ℝ))^l * cellCost b (s-l) h R ≤ exp (-u)/2

/-- Passing all the way to a literal for each tap also accounts for repeated taps. -/
theorem terminal (p : Chart Y v) (a d : Fin b → Fin N) (f : Fin b → Bit → Bit → Option Bit)
    {u δ R : ℝ} (e : EndStep b u δ R) (hb : 21 ≤ b) (hr : 0 < R) (hu : 0 < u) (hd : 0 < δ)
    (hs : (b:ℝ) ≤ p.S.card*u) (hev : p.S ⊆ univ.image evenPos)
    (hD : ∀ x, Y x → ((p.D x).card:ℝ) ≤ δ*p.S.card)
    (win : ∀ x, Y x → event (fun x q => Hit R (fun i => f i (v x (a i)) (v x (d i))) q) x) :
    density Y ≤ exp (-u) := by
  obtain ⟨hk,hl,hls,hh⟩ := e.params
  obtain ⟨hku,hsu,hδ,hR⟩ := e.sample
  let F := fun i => ({p.source (a i),p.source (d i)} : Finset _)
  let C := cheap univ F p.S e.k
  have hc : C ⊆ p.S := filter_subset ..
  have csize : p.S.card ≤ 2*C.card := by
    apply cheap_size _ _ _ hk
    have small (i) : (F i).card ≤ 2 := by unfold F; exact card_le_two
    have tot : ∑ i, (F i).card ≤ b*2 := by simpa using sum_le_sum (s:=univ) fun i _ => small i
    apply (Nat.mul_le_mul_left 2 tot).trans
    have h : (2:ℝ)*(b*2) ≤ p.S.card*(e.k:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hku (Nat.cast_nonneg (α:=ℝ) p.S.card)]
    exact_mod_cast h
  have cs : e.s ≤ C.card := by
    have h : (2:ℝ)*e.s ≤ p.S.card := le_of_mul_le_mul_right (hsu.trans hs) hu
    have h' : 2*e.s ≤ p.S.card := by exact_mod_cast h
    omega
  obtain ⟨B,hB,hbs,hcost⟩ := sample p hd hD C csize cs hl hδ
  let T := B.biUnion fun j => univ.filter fun i => j ∈ F i
  have tsize : (T.card:ℝ) ≤ R := by
    apply le_trans _ hR
    have h : T.card ≤ e.s*e.k := by
      apply card_biUnion_le.trans
      simpa [hbs,degree] using sum_le_sum (s:=B) fun j hj => show degree univ F j ≤ e.k from (mem_filter.mp (hB hj)).2
    exact_mod_cast h
  let z := fun x i => f i (v x (a i)) (v x (d i))
  let J := B.powersetCard e.l
  let Z := fun j : ↥J => fun x => Y x ∧ B ∩ p.D x ⊆ j.val
  have each (j : ↥J) : density (Z j) ≤ cellCost b (e.s-e.l) e.h R := by
    obtain ⟨js,jc⟩ := mem_powersetCard.mp j.property
    let A := B \ j.val
    let S := univ.filter fun i : Fin b => evenPos i ∈ A
    have simg : S.image evenPos = A := by
      ext i
      constructor
      · rintro hi; obtain ⟨k,hk,rfl⟩ := mem_image.mp hi; exact (mem_filter.mp hk).2
      intro hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (hev (hc (hB (mem_sdiff.mp hi).1)))
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hi⟩,rfl⟩
    have inj : Function.Injective (evenPos (b:=b)) := by
      intro i j h; exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (congrArg Fin.val h))
    have sc : S.card = e.s - e.l := by
      rw [← card_image_of_injective S inj,simg,show A = B \ j.val from rfl,card_sdiff_of_subset js,hbs,jc]
    obtain ⟨z',hz',eq⟩ := extend_mask (Z j) S (fun x => eraseMask T (z x)) (by
      intro x y hx hy ho
      rw [simg] at ho
      have sub : A ⊆ p.S \ p.D x := by
        intro i hi; obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨hc (hB hi),fun hm => hn (hx.2 (mem_inter.mpr ⟨hi,hm⟩))⟩
      funext i; by_cases ht : i ∈ T
      · simp [eraseMask,ht]
      have hv (k) (hk : p.source k ∈ F i) : v x k = v y k := by
        apply p.unary _ _ hx.1 hy.1 (off_mono sub ho)
        exact ho _ fun hm => ht (mem_biUnion.mpr ⟨_,(mem_sdiff.mp hm).1,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)
      simp [eraseMask,ht,z,hv (a i) (by simp [F]),hv (d i) (by simp [F])])
    rw [← sc]
    refine le_trans ?_ ((event_le _ hb).trans (masked_cell hb S z' hz' e.h hh hr))
    apply av_mono; intro x
    by_cases hx : Z j x
    · have hh := event_mono (E:=fun x q => 0 < size (z' x) ∧ √(R * size (z' x)) ≤ score (z' x) q)
        (win x hx.1) (fun q hq => by rw [eq x hx]; exact survives hr _ T tsize _ hq)
      simp only [flag,hx,hh,ite_true,le_refl]
    simp only [flag,hx,ite_false]; exact flag_nn _
  by_contra! h
  have nn : 0 ≤ cellCost b (e.s-e.l) e.h R := by unfold cellCost; have := gamma_pos; positivity
  have bound : (Fintype.card ↥J:ℝ) ≤ (2*(b:ℝ))^e.l := by
    rw [Fintype.card_coe,show J = B.powersetCard e.l from rfl,card_powersetCard]
    have hB' : B.card ≤ 2*b := by simpa using card_le_univ B
    exact_mod_cast (Nat.choose_le_pow B.card e.l).trans (Nat.pow_le_pow_left hB' e.l)
  obtain ⟨j,hj⟩ := rich_piece Y (fun x => Y x ∧ e.l < (B ∩ p.D x).card) Z
    (cellCost b (e.s-e.l) e.h R) (by linarith [e.cost,mul_le_mul_of_nonneg_right bound nn]) (by
      intro x hx hn
      obtain ⟨J',hj,hs,hc⟩ := exists_subsuperset_card_eq (s:=B ∩ p.D x) (t:=B) inter_subset_left
        (show (B ∩ p.D x).card ≤ e.l from le_of_not_gt fun h => hn ⟨hx,h⟩) (by omega)
      exact ⟨⟨J',mem_powersetCard.mpr ⟨hs,hc⟩⟩,hx,hj⟩)
  exact hj.not_ge (each j)

#print axioms terminal
end AlignedCells
