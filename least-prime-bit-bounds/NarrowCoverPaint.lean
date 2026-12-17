module
public import NarrowCoverScale

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow.Cover
open Finset GrowingBudget AdaptiveDivisorBounds
open scoped Classical
variable {A k m r w i l : ℕ} (F : Forest m r w)

/-- The coloring probability depends on the center but not on the winning
multiplicity. In particular the paint chosen below works across all winners. -/
lemma prob_range (hA : 100 ≤ A) (hk : 8 ≤ k) (i : ℕ) :
    0 ≤ prob A k i ∧ prob A k i ≤ 1/2 := by
  have hp := step_pos (A:=A) hk
  have hu := tiny hA hk
  refine ⟨pow_nonneg hp.le _,?_⟩
  apply (pow_le_pow_of_le_one hp.le (by linarith) (show 1 ≤ i+3 by omega)).trans
  rw [pow_one]; linarith

lemma mistakes (x : Input m) (hA : 100 ≤ A) (hk : 8 ≤ k) (h : Dominant (F.deg x) A k i l) (b : Bool) :
    ∑ c : Paint r, wt (prob A k i) c * ((F.errors c b x l).card:ℝ) ≤
      24*k*step A k * term (F.deg x) (prob A k i) l := by
  obtain ⟨hb,hu⟩ := prob_range hA hk i
  have hp := step_pos (A:=A) hk
  let S := univ.image (F.deg x)
  let a := (2*k:ℝ)*step A k
  let M := term (F.deg x) (prob A k i) l
  have hm : 0 ≤ M := by unfold M term freq; positivity
  have hv : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ 1/2 := by unfold a; linarith [k_step hA hk]
  simp only [Forest.errors, ← sum_boole (R:=ℝ),mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun j _ => mistake_upper hk h.small hb hu b (F.readers x j)))
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=F.deg x) (fun j hj => mem_image_of_mem _ hj)]
  apply le_trans (b:=∑ j ∈ S, 3*M * (if j = l then 0 else a^gap j l))
  · apply sum_le_sum; intro j _
    change (∑ v ∈ univ.filter (fun v => F.deg x v = j), if F.deg x v = l then (0:ℝ) else
      prob A k i ^ F.deg x v * 3 * (2*k:ℝ)^gap (F.deg x v) l) ≤ _
    rw [sum_congr rfl (g:=fun _ => if j = l then (0:ℝ) else prob A k i ^ j * 3 * (2*k:ℝ)^gap j l)
      (fun v hv => by rw [(mem_filter.mp hv).2]),sum_const,nsmul_eq_mul]
    by_cases e : j = l
    · simp [e]
    simp only [ite_eq_right e]
    unfold a M
    rw [mul_pow (2*k:ℝ) (step A k)]
    have z := mul_le_mul_of_nonneg_right (h.decay j) (show 0 ≤ (2*k:ℝ)^gap j l by positivity)
    unfold term freq at z ⊢; linarith only [z]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric a hv ha S l) (by positivity : 0 ≤ 3*M)).trans
  unfold M a; exact le_of_eq (by ring)

/-- Concentrate only the digits at the winning multiplicity. Every additional
core digit is already counted by the predictor's error set. -/
lemma main_variance (x : Input m) (b : Bool) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hl : l ≤ k) :
    ∑ c : Paint r, wt p c * (F.mainSize c b x l - term (F.deg x) p l)^2 ≤
      term (F.deg x) p l * (k*w:ℝ) := by
  let D := univ.filter (fun j => F.deg x j = l)
  let R := F.readers x
  let M := term (F.deg x) p l
  let X := fun c => F.mainSize c b x l
  have mean : ∑ c : Paint r, wt p c * X c = M := by
    unfold X Forest.mainSize
    simp only [mul_sum]; rw [sum_comm]
    change ∑ j ∈ D, ∑ c, wt p c * flag c b (R j) = _
    rw [sum_congr (s₁:=D) rfl (g:=fun _ => p^l) (fun j hj => (flag_mean p b (R j)).trans
      (congrArg (p^·) (show (R j).card = l from (mem_filter.mp hj).2))),sum_const,nsmul_eq_mul]
    rfl
  have row (v) (hv : v ∈ D) :
      ∑ j ∈ D, ∑ c, wt p c * (flag c b (R v) * flag c b (R j)) ≤ p^l * (M + k*w:ℝ) := by
    let S := (R v).biUnion (F.read x)
    have ri : (R v).card = l := (mem_filter.mp hv).2
    have sc : (D.filter fun j => j ∈ S).card ≤ k*w := by
      apply (card_le_card (show D.filter (· ∈ S) ⊆ S from fun _ hj => (mem_filter.mp hj).2)).trans
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => F.width x j)).trans
      simpa [ri] using Nat.mul_le_mul_right w hl
    have pair (j) (hj : j ∈ D) :
        ∑ c, wt p c * (flag c b (R v) * flag c b (R j)) ≤ p^l * (p^l + if j ∈ S then 1 else 0) := by
      have e (c) : flag c b (R v) * flag c b (R j) = flag c b (R v ∪ R j) := by
        have iff : allRead c b (R v ∪ R j) ↔ allRead c b (R v) ∧ allRead c b (R j) := by
          simp [allRead]; grind
        simp only [flag,iff]; split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
      simp_rw [e]; rw [flag_mean]
      split
      · have hle := card_le_card (subset_union_left (s₁:=R v) (s₂:=R j))
        apply (pow_le_pow_of_le_one hp hu (ri ▸ hle : l ≤ (R v ∪ R j).card)).trans
        nlinarith [sq_nonneg (p^l)]
      · rename_i hh
        have hd : Disjoint (R v) (R j) := by
          apply disjoint_left.mpr; intro a ha ha'
          exact hh (mem_biUnion.mpr ⟨a,ha,(mem_filter.mp ha').2⟩)
        rw [card_union_of_disjoint hd,ri,show (R j).card = l from (mem_filter.mp hj).2,pow_add,add_zero]
    apply (sum_le_sum pair).trans
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp l)
    exact add_le_add le_rfl (by exact_mod_cast sc)
  have second : ∑ c : Paint r, wt p c * (X c)^2 ≤ M * (M + k*w) := by
    unfold X Forest.mainSize
    simp only [sq,sum_mul_sum]; simp only [mul_sum]; rw [sum_comm]
    apply le_trans (b:=∑ _ ∈ D, p^l * (M+k*w))
    · apply sum_le_sum; intro j hj; rw [sum_comm]; exact row j hj
    · rw [sum_const,nsmul_eq_mul,← mul_assoc]; exact le_rfl
  change ∑ c : Paint r, wt p c * (X c - M)^2 ≤ M * (k*w:ℝ)
  have e (c) : wt p c * (X c - M)^2 = wt p c * X c^2 - 2*M*(wt p c * X c) + M^2 * wt p c := by ring
  rw [sum_congr rfl (fun c _ => e c),sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,mean,norm]
  linarith

def Good (A k i l : ℕ) (c : Paint r) (x : Input m) (b : Bool) :=
  let M := term (F.deg x) (prob A k i) l
  M/2 ≤ F.mainSize c b x l ∧ F.mainSize c b x l ≤ 4*M/3 ∧
    ((F.errors c b x l).card:ℝ) ≤ 1024*k*step A k*M

def Retained (A k i : ℕ) (c : Paint r) (x : Input m) :=
  ∃ l, Dominant (F.deg x) A k i l ∧ ∀ b, Good F A k i l c x b

lemma failure (x : Input m) (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : 0 < m)
    (hw : 100*(k:ℝ)*w ≤ m*unit A k) (h : Dominant (F.deg x) A k i l) (b : Bool) :
    (∑ c : Paint r, wt (prob A k i) c * (if Good F A k i l c x b then 0 else 1)) ≤ 1/8 := by
  let p := prob A k i
  let M := term (F.deg x) p l
  let X := fun c => F.mainSize c b x l
  let E := fun c => ((F.errors c b x l).card:ℝ)
  have hM : 0 < M := (mul_pos (Nat.cast_pos.mpr hm) (unit_pos hk)).trans_le h.large
  obtain ⟨hp,hu⟩ := prob_range hA hk i
  have hq := step_pos (A:=A) hk
  have hk' : 0 < k := by omega
  let Y := 1024*k*step A k*M
  have hy : 0 < Y := by unfold Y; positivity
  have bnd (c : Paint r) : (if Good F A k i l c x b then (0:ℝ) else 1) ≤
      9*(X c - M)^2/M^2 + E c/Y := by
    have e : 0 ≤ E c := by unfold E; positivity
    have h₁ : 0 ≤ 9*(X c - M)^2/M^2 := by positivity
    have h₂ : 0 ≤ E c/Y := by positivity
    split
    · positivity
    · rename_i hh
      change ¬ (M/2 ≤ X c ∧ X c ≤ 4*M/3 ∧ E c ≤ Y) at hh
      by_cases t : Y ≤ E c
      · exact ((one_le_div hy).mpr t).trans (le_add_of_nonneg_left h₁)
      apply le_trans _ (le_add_of_nonneg_right h₂)
      rw [le_div_iff₀ (by positivity)]
      rcases lt_or_ge (X c) (M/2) with h|h
      · nlinarith only [mul_nonneg (show 0 ≤ 2*M-3*X c by linarith) (show 0 ≤ 4*M-3*X c by linarith)]
      · have h' : 4*M/3 < X c := lt_of_not_ge fun u => hh ⟨h,u,(not_le.mp t).le⟩
        nlinarith only [mul_nonneg (show 0 ≤ 3*X c-2*M by linarith) (show 0 ≤ 3*X c-4*M by linarith)]
  apply le_trans (b:=∑ c : Paint r, (9 * (wt p c * (X c - M)^2)/M^2 + (wt p c * E c)/Y))
  · apply sum_le_sum; intro c _
    apply (mul_le_mul_of_nonneg_left (bnd c) (wt_nonneg hp hu c)).trans_eq; ring
  have divsum (f : Paint r → ℝ) (z : ℝ) : ∑ j, f j / z = (∑ j, f j) / z := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib,divsum,divsum,← mul_sum]
  apply le_trans (b:=9/100+24/1024) _ (by norm_num)
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    have hh : 100*(k:ℝ)*w ≤ M := hw.trans h.large
    have hv : ∑ c : Paint r, wt p c * (X c - M)^2 ≤ M * (k*w:ℝ) :=
      main_variance F x b hp (by linarith) h.small.le
    linarith only [hv,mul_le_mul_of_nonneg_left hh hM.le]
  · rw [div_le_iff₀ hy]
    apply (mistakes F x hA hk h b).trans
    unfold Y M p; exact le_of_eq (by ring)

theorem choose_paint (H : Finset (Input m)) (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : 0 < m)
    (hw : 100*(k:ℝ)*w ≤ m*unit A k) (ht : 2*(r*w)+m ≤ 2*(k*m)) :
    ∃ i, i < count k ∧ ∃ c : Paint r, H.card ≤ 8*(H.filter (Retained F A k i c)).card := by
  let valid := fun (x : Input m) i => ∃ l, Dominant (F.deg x) A k i l
  let S := fun i => H.filter (fun x => valid x i)
  have hc : 0 < count k := by unfold count; omega
  obtain ⟨i,hi,win⟩ := exists_max_image (range (count k)) (fun j => (S j).card)
    (nonempty_range_iff.mpr hc.ne')
  have hs : H.card ≤ 6*(S i).card := by
    have hh (x) (_ : x ∈ H) : count k ≤ 6*((range (count k)).filter (valid x)).card :=
      many (F.deg x) hA hk hm (F.readers_pos x)
        ((Nat.add_le_add (Nat.mul_le_mul_left 2 (F.total x)) le_rfl).trans ht)
    have eq : ∑ x ∈ H, ((range (count k)).filter (valid x)).card =
        ∑ j ∈ range (count k), (S j).card := by
      simp only [S,card_filter]; rw [sum_comm]
    have le := sum_le_sum hh
    rw [sum_const,smul_eq_mul,← mul_sum,eq] at le
    have up := sum_le_sum win
    rw [sum_const,smul_eq_mul,card_range] at up
    apply Nat.le_of_mul_le_mul_right _ hc
    exact le.trans ((Nat.mul_le_mul_left 6 up).trans_eq (by ring))
  let p := prob A k i
  let keep := Retained F A k i
  obtain ⟨hp,hu⟩ := prob_range hA hk i
  have good (x) (hx : x ∈ S i) : (3/4:ℝ) ≤
      ∑ c : Paint r, wt p c * (if keep c x then 1 else 0) := by
    obtain ⟨l,hl⟩ := (mem_filter.mp hx).2
    have f (b) := failure F x hA hk hm hw hl b
    have h₂ : ∑ c : Paint r, wt p c ≤ ∑ c : Paint r,
        (wt p c * (if keep c x then 1 else 0) + wt p c * (if Good F A k i l c x true then 0 else 1) +
        wt p c * (if Good F A k i l c x false then 0 else 1)) := by
      apply sum_le_sum; intro c _
      have hn : 0 ≤ wt p c := wt_nonneg hp hu c
      by_cases h : keep c x
      · rw [ite_eq_left h,mul_one]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> positivity)) (by split <;> positivity)
      rw [ite_eq_right h, mul_zero,zero_add]
      by_cases a : Good F A k i l c x true
      · have t : ¬Good F A k i l c x false := fun b => h ⟨l,hl,by intro d; cases d <;> assumption⟩
        simp [a,t]
      rw [ite_eq_right a,mul_one]; exact le_add_of_nonneg_right (by split <;> positivity)
    rw [AdaptiveDivisorBounds.norm,sum_add_distrib,sum_add_distrib] at h₂
    unfold p at *; linarith only [h₂,f true,f false]
  obtain ⟨c,_,best⟩ := exists_max_image (univ : Finset (Paint r))
    (fun d => ((S i).filter (keep d)).card) univ_nonempty
  refine ⟨i,mem_range.mp hi,c,?_⟩
  have he := sum_le_sum good
  rw [sum_const,nsmul_eq_mul,sum_comm] at he
  simp only [← mul_sum,sum_boole] at he
  have up : ((S i).card:ℝ) * (3/4) ≤ ∑ d : Paint r, wt p d * (H.filter (keep c)).card := by
    apply he.trans; apply sum_le_sum; intro d hd
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((best d hd).trans
      (card_le_card (filter_subset_filter _ (filter_subset _ _))))) (wt_nonneg hp hu d)
  rw [← sum_mul,AdaptiveDivisorBounds.norm,one_mul] at up
  have h' : 3*(S i).card ≤ 4*(H.filter (keep c)).card := by
    exact_mod_cast (show 3*((S i).card:ℝ) ≤ 4*(H.filter (keep c)).card by linarith)
  change H.card ≤ 8*(H.filter (keep c)).card
  omega

lemma sizes {x : Input m} {c : Paint r} (hA : 100 ≤ A) (hk : 8 ≤ k)
    (h : Dominant (F.deg x) A k i l) (hc : ∀ b, Good F A k i l c x b) (b : Bool) :
    let M := term (F.deg x) (prob A k i) l
    M/2 ≤ ((F.core c b x).card:ℝ) ∧ ((F.core c b x).card:ℝ) ≤ 3*M/2 ∧
      (F.errors c (!b) x l).card ≤ 2048*(k:ℝ)*step A k*(F.core c b x).card := by
  let S := (F.core c b x).filter fun j => F.deg x j = l
  have se : F.mainSize c b x l = (S.card:ℝ) := by
    simp only [Forest.mainSize,flag,sum_boole,S,Forest.core,filter_filter,and_comm]
  have sub : F.core c b x ⊆ S ∪ F.errors c b x l := by
    intro j hj
    by_cases z : F.deg x j = l
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,z⟩)
    apply mem_union_right; refine mem_filter.mpr ⟨mem_univ _,fun e => z ?_⟩
    have hh := (mem_filter.mp hj).2
    have eq : outside c b (F.readers x j) = F.readers x j := filter_true_of_mem (fun a ha => by simp [hh a ha])
    simpa [eq,Forest.deg] using (e.mp hh).1
  obtain ⟨h₁,h₂,h₃⟩ := hc b
  rw [se] at h₁ h₂
  have lo := h₁.trans (Nat.cast_le.mpr (show S.card ≤ (F.core c b x).card from card_filter_le _ _))
  refine ⟨lo,?_,?_⟩
  · have he : ((F.core c b x).card:ℝ) ≤ S.card + ((F.errors c b x l).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    have hn : 0 ≤ term (F.deg x) (prob A k i) l :=
      (mul_nonneg (Nat.cast_nonneg m) (unit_pos hk).le).trans h.large
    linarith only [he,h₂,h₃,hn,mul_le_mul_of_nonneg_right (k_step hA hk) hn]
  · apply (hc (!b)).2.2.trans
    linarith only [mul_le_mul_of_nonneg_left lo (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (step_pos (A:=A) hk).le)]

end LeastPrimeBitBounds.Narrow.Cover
