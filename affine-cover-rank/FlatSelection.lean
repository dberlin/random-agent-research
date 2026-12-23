import FlatGeometry

/-! Selecting a slice and a spread law. We use a squared hinge penalty in place of
finite minimax: a first variation gives a linear functional whose minimizers are
closed under meets. Choosing a deepest optimal slice makes its normal a minimizer. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ} {I : Type*}

private def Laws (H : Space n) : Set (Space n → ℝ) :=
  {p | (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1} ∩ ⋂ L, {p | 0 ≤ p L ∧ (H ≤ L ∨ p L = 0)}

private lemma laws_compact (H : Space n) : IsCompact (Laws H) := by
  have hc : IsCompact {p : Space n → ℝ | (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1} := by
    refine (isCompact_Icc (a := (0 : Space n → ℝ)) (b := 1)).of_isClosed_subset
      ((isClosed_le (continuous_const (y := (0 : Space n → ℝ))) continuous_id').inter
        (isClosed_eq (show Continuous fun p : Space n → ℝ => ∑ L, p L by fun_prop) continuous_const)) ?_
    intro p hp
    exact ⟨hp.1,fun L => (single_le_sum (f := p) (fun x _ => hp.1 x) (mem_univ L)).trans_eq hp.2⟩
  apply hc.inter_right
  refine isClosed_iInter fun L => ?_
  by_cases h : H ≤ L
  · simp only [h, true_or, and_true]; exact isClosed_le continuous_const (continuous_apply L)
  · simp only [h, false_or]
    exact (isClosed_le continuous_const (continuous_apply L)).inter
      (isClosed_eq (continuous_apply L) continuous_const)

private lemma law_self (H : Space n) : (fun L => if L = H then (1 : ℝ) else 0) ∈ Laws H := by
  classical
  refine ⟨⟨fun L => by dsimp; split <;> norm_num, by simp⟩, Set.mem_iInter.mpr fun L => ?_⟩
  simp only [Set.mem_ofPred_eq]
  split <;> subst_vars <;> simp

private def ev (p f : Space n → ℝ) : ℝ := ∑ L, p L * f L
private def rk (L : Space n) : ℝ := dim L
private def deficit (T : ℝ) (W L : Space n) := rk L - T * rk (W ⊓ L)
private def score (W : I → Space n) (T D : ℝ) (s : Finset I) (p : Space n → ℝ) :=
  D * (∑ i ∈ s, (max (ev p (deficit T (W i))) 0)^2) - ev p rk

private lemma hinge (x y : ℝ) : (max (x+y) 0)^2 ≤
    (max x 0)^2 + 2 * max x 0 * y + y^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
    rcases le_total 0 (x+y) with e|e
    · rw [max_eq_left e]; exact le_of_eq (by ring)
    · rw [max_eq_right e]; nlinarith [sq_nonneg (x+y)]
  · rw [max_eq_right h]
    rcases le_total 0 (x+y) with e|e
    · rw [max_eq_left e]; nlinarith
    · rw [max_eq_right e]; nlinarith [sq_nonneg y]

private lemma slope_nonneg {a b c : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → t ≤ a → 0 ≤ t*b+t^2*c) : 0 ≤ b := by
  by_contra! hb
  let t := min a (-b / (2 * (|c| + 1)))
  have ht : 0 < t := lt_min ha (div_pos (neg_pos.mpr hb) (by positivity))
  have hc := (le_div_iff₀ (by positivity : 0 < 2 * (|c| + 1))).mp
    (show t ≤ -b / (2 * (|c| + 1)) from min_le_right _ _)
  have ht' : b+t*c < 0 := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) ht.le]
  nlinarith [mul_neg_of_pos_of_neg ht ht', h t ht (min_le_left _ _)]

private lemma variation (W : I → Space n) (T D : ℝ) (hd : 0 ≤ D) (s : Finset I)
    (H : Space n) (p : Space n → ℝ) (hp : p ∈ Laws H)
    (opt : ∀ q ∈ Laws H, score W T D s p ≤ score W T D s q)
    (A B : Space n) (ha : 0 < p A) (hb : H ≤ B) :
    let wt (i : I) := D * (2 * max (ev p (deficit T (W i))) 0)
    (∑ i ∈ s, wt i * deficit T (W i) A) - rk A ≤
      (∑ i ∈ s, wt i * deficit T (W i) B) - rk B := by
  classical
  intro wt
  let d (i : I) := deficit T (W i) B - deficit T (W i) A
  rw [← sub_nonneg]
  apply slope_nonneg (c := D * ∑ i ∈ s, d i ^ 2) ha
  intro t ht hta
  let q (L : Space n) := p L - (if L = A then t else 0) + (if L = B then t else 0)
  have nn (L : Space n) : 0 ≤ q L := by
    unfold q; split_ifs <;> subst_vars <;> linarith [hp.1.1 L]
  have hq : q ∈ Laws H := by
    refine ⟨⟨nn, by simp [q, sum_add_distrib, sum_sub_distrib, hp.1.2]⟩,
      Set.mem_iInter.mpr fun L => ⟨nn L, ?_⟩⟩
    by_cases h : H ≤ L
    · exact .inl h
    have hz := ((Set.mem_iInter.mp hp.2 L).2).resolve_left h
    have hla : L ≠ A := by rintro rfl; exact ha.ne' hz
    have hlb : L ≠ B := by rintro rfl; contradiction
    exact .inr (by simp [q, hz, hla, hlb])
  have shift (f : Space n → ℝ) : ev q f = ev p f + t * (f B - f A) := by
    simp [ev, q, add_mul, sub_mul, ite_mul, sum_add_distrib, sum_sub_distrib]; ring
  have e := opt q hq
  unfold score at e
  rw [shift rk] at e
  have e' (i : I) : D * (max (ev q (deficit T (W i))) 0)^2 ≤
      D * (max (ev p (deficit T (W i))) 0)^2 +
      t * (wt i * deficit T (W i) B - wt i * deficit T (W i) A) + t^2 * (D * d i ^ 2) := by
    rw [shift]
    refine (mul_le_mul_of_nonneg_left (hinge _ _) hd).trans_eq ?_
    unfold d wt; ring
  have eh := sum_le_sum (s := s) fun i _ => e' i
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at eh
  linarith only [eh,e]

private lemma rk_mod (U V : Space n) : rk U + rk V = rk (U ⊓ V) + rk (U ⊔ V) := by
  unfold rk; exact_mod_cast dim_mod U V

private lemma deficit_submod (T : ℝ) (ht : 0 ≤ T) (W A B : Space n) :
    deficit T W (A ⊓ B) + deficit T W (A ⊔ B) ≤ deficit T W A + deficit T W B := by
  have h : rk ((W ⊓ A) ⊔ (W ⊓ B)) ≤ rk (W ⊓ (A ⊔ B)) := by
    unfold rk; exact_mod_cast Submodule.finrank_mono (sup_le
      (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  have he := rk_mod (W ⊓ A) (W ⊓ B)
  rw [show W ⊓ A ⊓ (W ⊓ B) = W ⊓ (A ⊓ B) by ac_rfl] at he
  unfold deficit
  linarith only [rk_mod A B, mul_le_mul_of_nonneg_left h ht, congrArg (fun x => T * x) he]

/-- Minimize over the compact simplex for each eligible slice, then break ties
in favor of higher codimension. -/
private lemma optimum [Fintype I] (W : I → Space n) (T D : ℝ)
    (ok : Space n → Finset I → Prop) (init : ok ⊥ univ) :
    ∃ H s p, ok H s ∧ p ∈ Laws H ∧ ∀ J u q, ok J u → q ∈ Laws J →
      score W T D s p ≤ score W T D u q ∧
      (score W T D u q ≤ score W T D s p → dim J ≤ dim H) := by
  classical
  let S := univ.filter (fun z : Space n × Finset I => ok z.1 z.2)
  have ne : S.Nonempty := ⟨(⊥,univ), mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have ex (z : Space n × Finset I) : ∃ p ∈ Laws z.1,
      IsMinOn (score W T D z.2) (Laws z.1) p := by
    apply (laws_compact _).exists_isMinOn ⟨_, law_self _⟩
    unfold score ev; fun_prop
  choose p hp hm using ex
  let F (z : Space n × Finset I) := score W T D z.2 (p z)
  obtain ⟨a,ha,hmin⟩ := exists_min_image S F ne
  obtain ⟨z,hz,hmax⟩ := exists_max_image (S.filter fun z => F z ≤ F a) (fun z => dim z.1)
    ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩⟩
  obtain ⟨hz',hle⟩ := mem_filter.mp hz
  refine ⟨z.1,z.2,p z,(mem_filter.mp hz').2,hp z,?_⟩
  intro J u q ho hq
  have hju : (J,u) ∈ S := mem_filter.mpr ⟨mem_univ _,ho⟩
  have hq' : F (J,u) ≤ score W T D u q := hm (J,u) hq
  exact ⟨hle.trans ((hmin _ hju).trans hq'), fun e => hmax (J,u)
    (mem_filter.mpr ⟨hju,hq'.trans (e.trans hle)⟩)⟩

/-- Slice selection for an arbitrary hereditary restriction criterion. -/
theorem select [Fintype I] (W : I → Space n) {w : ℕ} (hw : ∀ i, dim (W i) ≤ w)
    (T : ℝ) (ht : 0 < T) (ok : Space n → Finset I → Prop) (init : ok ⊥ univ)
    (ne : ∀ H s, ok H s → s.Nonempty)
    (down : ∀ H s, ok H s → ∀ J, H ≤ J → ∃ u ⊆ s, ok J u) :
    ∃ H s, ok H s ∧ (dim H : ℝ) ≤ T*w + 1/2 ∧
      (H = ⊤ ∨ ∃ p : s → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∀ J, H ≤ J →
        T * (∑ i, p i * ((dim (W i ⊓ J) : ℝ) - dim (W i ⊓ H))) ≤ (dim J : ℝ) - dim H) := by
  classical
  let D : ℝ := 4 * (n+1 : ℝ)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨H,s,p,ho,hp,opt⟩ := optimum W T D ok init
  have bound : (dim H : ℝ) ≤ T*w + 1/2 := by
    have z := (opt _ _ _ init (law_self _)).1
    have ez : score W T D univ (fun L => if L = ⊥ then 1 else 0) = 0 := by
      have hb : rk (⊥ : Space n) = 0 := by simp [rk,dim]
      have hz' (i : I) : deficit T (W i) ⊥ = 0 := by rw [deficit, inf_bot_eq, hb]; ring
      simp [score, ev, hz', hb]
    rw [ez, score] at z
    have mn : rk H ≤ ev p rk := by
      calc
        _ = ∑ L, p L * rk H := by rw [← sum_mul,hp.1.2,one_mul]
        _ ≤ _ := by
          refine sum_le_sum fun L _ => ?_
          rcases (Set.mem_iInter.mp hp.2 L).2 with h|h
          · exact mul_le_mul_of_nonneg_left (by unfold rk; exact_mod_cast Submodule.finrank_mono h) (hp.1.1 L)
          · simp [h]
    have mx : ev p rk ≤ n := by
      calc
        _ ≤ ∑ L, p L * (n:ℝ) := sum_le_sum fun L _ =>
          mul_le_mul_of_nonneg_left (by unfold rk; exact_mod_cast dim_le L) (hp.1.1 L)
        _ = _ := by rw [← sum_mul,hp.1.2,one_mul]
    obtain ⟨i,hi⟩ := ne _ _ ho
    have dl : ev p rk - T*w ≤ ev p (deficit T (W i)) := by
      calc
        _ = ∑ L, p L * (rk L - T*w) := by
          simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.1.2,one_mul,ev]
        _ ≤ _ := by
          refine sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (sub_le_sub_left
            (mul_le_mul_of_nonneg_left ?_ ht.le) _) (hp.1.1 L)
          unfold rk; exact_mod_cast (Submodule.finrank_mono inf_le_left).trans (hw i)
    have si := single_le_sum (f := fun i => (max (ev p (deficit T (W i))) 0)^2)
      (fun _ _ => sq_nonneg _) hi
    by_contra! e
    change T*w+1/2 < rk H at e
    have h : (1:ℝ)/2 < max (ev p (deficit T (W i))) 0 :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h' := mul_lt_mul_of_pos_left (show (1:ℝ)/4 < _ from
      lt_of_lt_of_le (show (1:ℝ)/4 < (max (ev p (deficit T (W i))) 0)^2 by nlinarith) si) hd
    unfold D at h' z; linarith only [z,mx,h']
  refine ⟨H,s,ho,bound,?_⟩
  by_cases hh : H = ⊤
  · exact .inl hh
  right
  let wt (i : I) := D * (2 * max (ev p (deficit T (W i))) 0)
  have nn (i : I) : 0 ≤ wt i := by unfold wt; positivity
  let F (L : Space n) := (∑ i ∈ s, wt i * deficit T (W i) L) - rk L
  have sub (A B : Space n) : F (A ⊓ B) + F (A ⊔ B) ≤ F A + F B := by
    have h := sum_le_sum (s := s) fun i _ =>
      mul_le_mul_of_nonneg_left (deficit_submod T ht.le (W i) A B) (nn i)
    simp only [mul_add, sum_add_distrib] at h
    unfold F; linarith only [h, rk_mod A B]
  let S := univ.filter fun L => H ≤ L ∧ ∀ J, H ≤ J → F L ≤ F J
  have pos (L : Space n) (hl : 0 < p L) : L ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ((Set.mem_iInter.mp hp.2 L).2).resolve_right hl.ne',?_⟩
    exact fun J hj => variation W T D hd.le s H p hp (fun q hq => (opt _ _ _ ho hq).1) L J hl hj
  obtain ⟨L,_,hl⟩ := exists_ne_zero_of_sum_ne_zero (hp.1.2.trans_ne one_ne_zero)
  obtain ⟨A,ha,hmin⟩ := exists_min_image S dim ⟨L,pos L ((hp.1.1 L).lt_of_ne hl.symm)⟩
  obtain ⟨haH,haF⟩ := (mem_filter.mp ha).2
  have low (B : Space n) (hb : B ∈ S) : A ≤ B := by
    obtain ⟨hbH,hbF⟩ := (mem_filter.mp hb).2
    have h : A ⊓ B ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,le_inf haH hbH, fun J hj => ?_⟩
      linarith only [sub A B, haF J hj, hbF _ (haH.trans (le_sup_left : A ≤ A ⊔ B))]
    exact (show A ≤ A ⊓ B from by
      rcases (inf_le_left : A ⊓ B ≤ A).eq_or_lt with e|e
      · exact e.ge
      · exact False.elim ((hmin _ h).not_gt (Submodule.finrank_lt_finrank_of_lt e))).trans inf_le_right
  obtain ⟨u,hu,hou⟩ := down H s ho A haH
  have hpa : p ∈ Laws A := by
    refine ⟨hp.1, Set.mem_iInter.mpr fun L => ⟨hp.1.1 L, ?_⟩⟩
    exact or_iff_not_imp_right.mpr fun h => low L (pos L ((hp.1.1 L).lt_of_ne (Ne.symm h)))
  have he : score W T D u p ≤ score W T D s p := by
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _) hd.le) _
  have ae : A = H := by
    rcases haH.eq_or_lt with e|e
    · exact e.symm
    exact False.elim (((opt _ _ _ hou hpa).2 he).not_gt (Submodule.finrank_lt_finrank_of_lt e))
  rw [ae] at haF
  let C := ∑ i ∈ s, wt i
  have ineq (J : Space n) (hj : H ≤ J) :
      T * (∑ i ∈ s, wt i * (rk (W i ⊓ J) - rk (W i ⊓ H))) ≤
        C * (rk J - rk H) - (rk J - rk H) := by
    have e := haF J hj
    simp only [F, deficit, mul_sub, sum_sub_distrib, ← sum_mul,
      show ∀ x y : ℝ, x * (T * y) = T * (x * y) from fun _ _ => mul_left_comm _ _ _, ← mul_sum] at e
    simp only [C, mul_sub, sum_sub_distrib]; linarith only [e]
  have cp : 0 < C := by
    have aux := ineq ⊤ le_top
    have hlt : rk H < rk (⊤ : Space n) := by
      unfold rk; exact_mod_cast Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hh)
    have hnn : 0 ≤ T * (∑ i ∈ s, wt i * (rk (W i ⊓ ⊤) - rk (W i ⊓ H))) := by
      refine mul_nonneg ht.le (sum_nonneg fun i _ => mul_nonneg (nn i) (sub_nonneg.mpr ?_))
      unfold rk; exact_mod_cast Submodule.finrank_mono (inf_le_inf_left (W i) le_top)
    by_contra! e
    linarith only [aux, hnn, hlt, mul_nonpos_of_nonpos_of_nonneg e (sub_nonneg.mpr hlt.le)]
  refine ⟨fun i => wt i / C, fun i => div_nonneg (nn _) cp.le, ?_, ?_⟩
  · rw [← sum_div, sum_coe_sort s wt]; exact div_self cp.ne'
  intro J hj
  change T * (∑ i : s, wt i / C * (rk (W i ⊓ J) - rk (W i ⊓ H))) ≤ rk J - rk H
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, sum_coe_sort s (fun i => wt i * (rk (W i ⊓ J) - rk (W i ⊓ H))),
    ← mul_div_assoc, div_le_iff₀ cp]
  have hle : rk H ≤ rk J := by unfold rk; exact_mod_cast Submodule.finrank_mono hj
  linarith only [ineq J hj,hle]

end
end AffineCoverRank.Flats
