import FlatGeometry
import Overlap

/-! Entropy loss of a uniform finite set modulo arbitrary binary subspaces. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n : ℕ}

def cell (S : Finset (Cube n)) (U : Space n) (x : Cube n) : Finset (Cube n) := by
  classical
  exact S.filter fun y => y + x ∈ U
lemma mem_cell {S : Finset (Cube n)} {U : Space n} {x y : Cube n} :
    y ∈ cell S U x ↔ y ∈ S ∧ y + x ∈ U := by classical exact mem_filter
lemma self_cell {S : Finset (Cube n)} (U : Space n) {x} (hx : x ∈ S) : x ∈ cell S U x :=
  mem_cell.mpr ⟨hx, by simp [add_self_cube]⟩
lemma cell_eq (S : Finset (Cube n)) {U : Space n} {x y} (h : x+y ∈ U) :
    cell S U x = cell S U y := by
  ext z; rw [mem_cell,mem_cell]
  have e : ∀ a b, a+b ∈ U → z+a ∈ U → z+b ∈ U := by
    intro a b hab hza
    simpa only [add_assoc, ← add_assoc a, add_self_cube, zero_add] using U.add_mem hza hab
  exact and_congr_right fun _ => ⟨e _ _ h,e _ _ (by rwa [add_comm])⟩
lemma cell_mono (S : Finset (Cube n)) {U V : Space n} (h : U ≤ V) (x : Cube n) :
    cell S U x ⊆ cell S V x := fun _ hy =>
  mem_cell.mpr ⟨(mem_cell.mp hy).1,h (mem_cell.mp hy).2⟩
lemma cell_pos {S : Finset (Cube n)} (U : Space n) {x} (h : x ∈ S) :
    0 < ((cell S U x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,self_cell U h⟩)
lemma cell_all (U : Space n) (x : Cube n) : (cell univ U x).card = 2 ^ dim U := by
  classical
  rw [← dim_card U, ← card_univ]
  refine card_bij' (fun y h => ⟨y+x,(mem_cell.mp h).2⟩) (fun y _ => y.val+x)
    (fun _ _ => mem_univ _) (fun y _ => mem_cell.mpr ⟨mem_univ _,?_⟩) ?_ ?_
  · simp [add_assoc,add_self_cube]
  · intro y _; simp [add_assoc,add_self_cube]
  · intro y _; apply Subtype.ext; simp [add_assoc,add_self_cube]

private lemma ratio_bound (S R : Finset (Cube n)) (U V : Space n) (y : Cube n) :
    ∑ x ∈ cell S V y, ((cell R U x).card : ℝ) / (cell S (U ⊓ V) x).card ≤
      (cell R (U ⊔ V) y).card := by
  classical
  let D := cell R (U ⊔ V) y
  let w (x : Cube n) := (1:ℝ) / (cell S (U ⊓ V) x).card
  have expand (x) (hx : x ∈ cell S V y) :
      ((cell R U x).card : ℝ) / (cell S (U ⊓ V) x).card =
      ∑ z ∈ D, if z+x ∈ U then w x else 0 := by
    have e : D.filter (fun z => z+x ∈ U) = cell R U x := by
      ext z; rw [mem_filter,mem_cell,mem_cell]
      refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
      exact Submodule.mem_sup.mpr ⟨_,h.2,_,(mem_cell.mp hx).2, by
        rw [← add_assoc,add_assoc z x x,add_self_cube,add_zero]⟩
    rw [← sum_filter,e,sum_const,nsmul_eq_mul]; unfold w; ring
  rw [sum_congr rfl expand,sum_comm]
  calc
    _ ≤ ∑ _z ∈ D, (1:ℝ) := by
      refine sum_le_sum fun z _ => ?_
      rw [← sum_filter]
      let A := (cell S V y).filter fun x => z+x ∈ U
      rcases A.eq_empty_or_nonempty with he|⟨a,ha⟩
      · rw [show (cell S V y).filter (fun x => z+x ∈ U) = ∅ from he,sum_empty]; norm_num
      have sub (x) (hx : x ∈ A) : x+a ∈ U ⊓ V := by
        obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
        obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
        change x+a ∈ U ∧ x+a ∈ V
        constructor
        · simpa only [add_add_add_comm z x z a,add_self_cube,zero_add] using U.add_mem hx2 ha2
        · simpa only [add_add_add_comm x y a y,add_self_cube,add_zero] using
            V.add_mem (mem_cell.mp hx1).2 (mem_cell.mp ha1).2
      have hs : A ⊆ cell S (U ⊓ V) a := fun x hx =>
        mem_cell.mpr ⟨(mem_cell.mp (mem_filter.mp hx).1).1,sub x hx⟩
      have hp := cell_pos (U ⊓ V) (mem_cell.mp (hs ha)).1
      change ∑ x ∈ A, w x ≤ _
      rw [sum_congr rfl (show ∀ x ∈ A, w x = w a from fun x hx => by
        unfold w; rw [cell_eq S (sub x hx)]),sum_const,nsmul_eq_mul]
      unfold w
      rw [← mul_div_assoc,mul_one,div_le_one hp]
      exact_mod_cast card_le_card hs
    _ = _ := by simp [D]

/-- Summing a local bound over the cells only once. -/
private lemma from_cells (S : Finset (Cube n)) (V : Space n) (f : Cube n → ℝ)
    (h : ∀ y ∈ S, ∑ x ∈ cell S V y, f x ≤ 0) : ∑ x ∈ S, f x ≤ 0 := by
  classical
  let c x := cell S V x
  have e (x) (hx : x ∈ S) : f x = ∑ y ∈ S, if x+y ∈ V then f x / (c y).card else 0 := by
    rw [← sum_filter,show S.filter (fun y => x+y ∈ V) = c x by
      ext y; rw [mem_filter,mem_cell,add_comm x y]]
    rw [sum_congr rfl (show ∀ y ∈ c x, f x / (c y).card = f x / (c x).card from
      fun y hy => by unfold c; rw [cell_eq S (mem_cell.mp hy).2]),sum_const,nsmul_eq_mul]
    exact (mul_div_cancel₀ _ (cell_pos V hx).ne').symm
  rw [sum_congr rfl e,sum_comm]
  refine sum_nonpos fun y hy => ?_
  rw [← sum_filter,← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (h y hy) (by positivity)

def bits (S : Finset (Cube n)) (U : Space n) : ℝ := ∑ x ∈ S, logb 2 (cell S U x).card

/-- The same counting inequality gives supermodularity (`R = S`) and the rank
Lipschitz bound (`R = univ`). -/
private lemma four_cells (S R : Finset (Cube n)) (hs : S ⊆ R) (U V : Space n) :
    (∑ x ∈ S, logb 2 (cell R U x).card) + bits S V ≤
      bits S (U ⊓ V) + ∑ x ∈ S, logb 2 (cell R (U ⊔ V) x).card := by
  unfold bits
  rw [← sub_nonpos,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply from_cells S V
  intro y hy
  have hb := cell_pos V hy
  have hd := cell_pos (U ⊔ V) (hs hy)
  let b : ℝ := (cell S V y).card
  let d : ℝ := (cell R (U ⊔ V) y).card
  have hbd : 0 < b/d := div_pos hb hd
  apply nonpos_of_mul_nonpos_left _ (log_pos (by norm_num : (1:ℝ) < 2))
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ cell S V y, (((cell R U x).card : ℝ) / (cell S (U ⊓ V) x).card * (b/d) - 1) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx1,hx2⟩ := mem_cell.mp hx
      have ha := cell_pos U (hs hx1)
      have hc := cell_pos (U ⊓ V) hx1
      have e := log_le_sub_one_of_pos (mul_pos (div_pos ha hc) hbd)
      rw [log_mul (div_pos ha hc).ne' hbd.ne', log_div ha.ne' hc.ne', log_div hb.ne' hd.ne'] at e
      rw [cell_eq S hx2,cell_eq R (show x+y ∈ U ⊔ V from (le_sup_right : V ≤ U ⊔ V) hx2)]
      have hp := log_pos (by norm_num : (1:ℝ) < 2)
      simp only [logb, sub_mul, add_mul, div_mul_cancel₀ _ hp.ne']
      linarith only [e]
    _ ≤ 0 := by
      rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one,sub_nonpos]
      refine (mul_le_mul_of_nonneg_right (ratio_bound S R U V y) hbd.le).trans_eq ?_
      exact mul_div_cancel₀ _ hd.ne'

lemma bits_super (S : Finset (Cube n)) (U V : Space n) :
    bits S U + bits S V ≤ bits S (U ⊓ V) + bits S (U ⊔ V) := four_cells S S Subset.rfl U V
lemma bits_rank (S : Finset (Cube n)) {U V : Space n} (h : U ≤ V) :
    (S.card : ℝ) * dim U + bits S V ≤ bits S U + (S.card : ℝ) * dim V := by
  have e := four_cells S univ (subset_univ _) U V
  simpa [cell_all,logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    inf_eq_left.mpr h,sup_eq_right.mpr h] using e
lemma bits_mono (S : Finset (Cube n)) : Monotone (bits S) := by
  intro U V h
  exact sum_le_sum fun x hx => logb_le_logb_of_le (by norm_num) (cell_pos U hx)
    (by exact_mod_cast card_le_card (cell_mono S h x))
lemma bits_nonneg (S : Finset (Cube n)) (V : Space n) : 0 ≤ bits S V :=
  sum_nonneg fun x hx => logb_nonneg (by norm_num) (by
    exact_mod_cast card_pos.mpr ⟨x,self_cell V hx⟩)
lemma bits_le (S : Finset (Cube n)) {R : ℝ} (hr : S.card ≤ R) (V : Space n) :
    bits S V ≤ S.card * logb 2 R := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => logb_le_logb_of_le (by norm_num) (cell_pos V hx)
    ((Nat.cast_le.mpr (card_le_card (fun _ h => (mem_cell.mp h).1))).trans hr)

variable {I : Type*} [Fintype I]
/-- A law imposing a simultaneous intersection-rank budget on all subspaces. -/
structure Spread (U : I → Space n) (T : ℝ) (p : I → ℝ) : Prop where
  pos : 0 < T
  nn : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  cap : ∀ A, T * (∑ i, p i * dim (U i ⊓ A)) ≤ dim A

variable {U : I → Space n} {T : ℝ} {p : I → ℝ}
lemma Spread.increment (h : Spread U T p) (S : Finset (Cube n)) (B : Space n)
    {R : ℝ} (hr : S.card ≤ R) :
    T * (∑ i, p i * (bits S (B ⊔ U i) - bits S B)) ≤ S.card * (logb 2 R + dim B) := by
  classical
  let F (A : Space n) := bits S (B ⊔ A) - bits S B + S.card * (dim (B ⊓ A) : ℝ)
  have hn (A : Space n) : 0 ≤ (S.card : ℝ) * dim (B ⊓ A) := by positivity
  have hm : Monotone F := by
    intro A C hac
    apply add_le_add (sub_le_sub_right (bits_mono S (sup_le_sup_left hac B)) _)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Submodule.finrank_mono
      (inf_le_inf_left B hac))) (by positivity)
  have hs (A C : Space n) : F A + F C ≤ F (A ⊓ C) + F (A ⊔ C) := by
    let r (L : Space n) := (S.card : ℝ) * dim L
    have modl (D E : Space n) : r D + r E = r (D ⊓ E) + r (D ⊔ E) := by
      unfold r; rw [← mul_add,← mul_add]; congr 1; exact_mod_cast dim_mod D E
    have e := bits_super S (B ⊔ A) (B ⊔ C)
    rw [show B ⊔ A ⊔ (B ⊔ C) = B ⊔ (A ⊔ C) by simp [sup_assoc,sup_left_comm]] at e
    have f := bits_rank S (show B ⊔ A ⊓ C ≤ (B ⊔ A) ⊓ (B ⊔ C) from
      le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _))
    have a := modl (B ⊔ A) (B ⊔ C)
    rw [show B ⊔ A ⊔ (B ⊔ C) = B ⊔ (A ⊔ C) by simp [sup_assoc,sup_left_comm]] at a
    change _ + r _ + (_ + r _) ≤ _ + r _ + (_ + r _)
    change r _ + _ ≤ _ + r _ at f
    linarith only [e,f,a,modl A C,modl B A,modl B C,modl B (A ⊓ C),modl B (A ⊔ C)]
  have e := overlap_supermodular dim (by simp [dim]) (fun _ _ he =>
    Submodule.finrank_lt_finrank_of_lt he) dim_mod (fun i => T*p i)
    (fun i => mul_nonneg h.pos.le (h.nn _)) U 1 (by
      intro A; simp only [mul_assoc,← mul_sum,one_mul]; exact h.cap A) F
    (by simp [F,dim]) hm hs
  rw [one_mul] at e
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) (e.trans ?_)
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn _))
      (mul_nonneg h.pos.le (h.nn _))
  · simp only [F,sup_top_eq,inf_top_eq,mul_add]
    linarith only [bits_nonneg S B,bits_le S hr ⊤]

end
end AffineCoverRank.Flats
