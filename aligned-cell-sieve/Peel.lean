import Reduction
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n N L : ℕ} {Y : Word n → Prop} {v : Word n → Word N}

structure Step (W u u' δ : ℝ) where
  L : ℕ
  k : ℕ
  G : ℕ
  m : ℝ
  t : ℝ
  z : ℝ
  r : ℝ
  hp : 0 < L ∧ 0 < k ∧ 0 < m ∧ 0 < t ∧ 0 < r
  sizes : 2*u ≤ k ∧ 4*L*u ≤ u' ∧ W ≤ G*r
  loss : (2*k/L*m^2*W + z)*u ≤ δ*W
  cost : stageCost L W k m t z r + (L:ℝ)*2^G * exp (-u') ≤ exp (-u)

private theorem good_group (L : ℕ) (d n : ℝ) (hd : 0 < d) (hn : 0 < n)
    (s o : Fin L → ℝ) (ho : ∀ j, 0 ≤ o j)
    (hs : n ≤ 2 * ∑ j, s j) (h : ∑ j, o j ≤ 2*d*n) :
    ∃ j, n ≤ 4*L*s j ∧ o j ≤ 8*d*s j := by
  have hl : 0 < L := by by_contra! he; obtain rfl := Nat.eq_zero_of_le_zero he; simp at hs; linarith
  let _ : NeZero L := ⟨hl.ne'⟩
  have sum : (∑ _ : Fin L, 2*d*n/L) ≤ ∑ j, (8*d*s j - o j) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (L:ℝ) ≠ 0),
      sum_sub_distrib,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hs hd.le]
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty sum
  have hp : 0 < 2*d*n/L := by positivity
  refine ⟨j,?_,by linarith⟩
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < L)).mp (hj.trans (sub_le_self _ (ho j)))
  apply le_of_mul_le_mul_left _ hd; linarith

theorem peel (p : Chart Y v) (A : Layer N) {W u u' δ : ℝ} (R : Step W u u' δ)
    (hu : 0 < u) (hd : 0 < δ) (hw : 0 < W) (hA : (A.wires:ℝ) ≤ W)
    (hS : W ≤ p.S.card * u) (hD : ∀ x, Y x → ((p.D x).card:ℝ) ≤ δ*p.S.card)
    (hy : exp (-u) < density Y) :
    ∃ Z : Word n → Prop, (∀ x, Z x → Y x) ∧ exp (-u') < density Z ∧
      ∃ q : Chart Z (fun x => A.run (v x)), q.S ⊆ p.S ∧ W ≤ q.S.card * u' ∧
        ∀ x, Z x → ((q.D x).card:ℝ) ≤ (8*δ)*q.S.card := by
  obtain ⟨hL,hk,hm,ht,hr⟩ := R.hp
  obtain ⟨hk',hL',hG⟩ := R.sizes
  let F := p.targets A
  let C := cheap A.gates F p.S R.k
  have hc : C ⊆ p.S := filter_subset ..
  have hF : ∑ g ∈ A.gates, ((F g).card:ℝ) ≤ W := by
    rw [← Nat.cast_sum]; exact (Nat.cast_le.mpr (p.budget A)).trans hA
  have cs : p.S.card ≤ 2*C.card := cheap_size _ _ _ hk (by
    have e : 2 * (∑ g ∈ A.gates, ((F g).card:ℝ)) ≤ p.S.card*(R.k:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) p.S.card)]
    exact_mod_cast e)
  obtain ⟨c,hcol⟩ := color A.gates F C (k:=R.k) (fun i hi => (mem_filter.mp hi).2) hL
  let B := group C c
  have sub (j) : B j ⊆ C := filter_subset ..
  let s := A.gates.filter fun g => 0 < (F g).card ∧ ((F g).card:ℝ) ≤ R.r
  let H := A.gates.filter fun g => R.r < ((F g).card:ℝ)
  have hs : s ⊆ A.gates := filter_subset ..
  have sw : ∑ g ∈ s, ((F g).card:ℝ) ≤ W :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hF
  have sc : (s.card:ℝ) ≤ W := by
    refine le_trans ?_ sw
    simpa using sum_le_sum (s:=s) fun g hg =>
      show (1:ℝ) ≤ (F g).card by exact_mod_cast (mem_filter.mp hg).2.1
  have hH : H.card ≤ R.G := by
    have hh : (H.card:ℝ)*R.r ≤ W := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (s:=H) fun g hg => (mem_filter.mp hg).2.le).trans
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hF)
    exact_mod_cast le_of_mul_le_mul_right (hh.trans hG) hr
  obtain ⟨a,ha,hscale,hz,he⟩ := p.chart_forms A C hc R.m hm
  let E := fun x => ¬ Safe s F B (a x) R.m R.t R.z x
  have fail : density E ≤ stageCost R.L W R.k R.m R.t R.z R.r := by
    apply stage_condition p A C hc s B a ha hz
    intro x
    apply safe_estimate _ _ _ _ _ _ _ _ _ _ hm ht hr (by positivity) sw sc (fun g hg => (mem_filter.mp hg).2.2)
      (fun g => F g ∩ (C \ p.D x)) (fun g _ => hz x g)
    intro i; apply Nat.cast_le.mpr
    by_cases h : i ∈ C
    · apply le_trans _ (show degree A.gates F i ≤ R.k from (mem_filter.mp h).2)
      apply card_le_card; intro g hg
      obtain ⟨h1,h2⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hs h1,(mem_inter.mp h2).1⟩
    simp [degree,h]
  let O := fun x j => omissions s F (a x) R.t (p.D x) (B j) x
  let Z := fun w : Fin R.L × (↥H → Bit) => fun x => Y x ∧ ¬ E x ∧
    (p.S.card:ℝ) ≤ 4*R.L*((B w.1).card:ℝ) ∧ ((O x w.1).card:ℝ) ≤ 8*δ*(B w.1).card ∧
    ∀ g : ↥H, A.run (v x) g = w.2 g
  have hcost : density E + Fintype.card (Fin R.L × (↥H → Bit)) * exp (-u') < density Y := by
    refine lt_of_le_of_lt (le_trans (add_le_add fail ?_) R.cost) hy
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Bit,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    gcongr; norm_num
  have np : 0 < (p.S.card:ℝ) := pos_of_mul_pos_left (hw.trans_le hS) hu.le
  obtain ⟨⟨j,w⟩,hj⟩ := rich_piece Y E Z _ hcost (by
    intro x hx h
    have safe := not_not.mp h
    have hh := omitted_cost s F C (p.D x) c (a x) x (fun g _ => hscale x g) safe hL
      (fun g hg => hcol g (hs hg))
    have lo : (∑ j, ((O x j).card:ℝ)) ≤ 2*δ*p.S.card := by
      apply hh.trans
      have d : 2*(R.k:ℝ)/R.L*R.m^2*W + R.z ≤ δ*p.S.card := by
        apply le_of_mul_le_mul_right _ hu
        rw [mul_assoc δ]; exact R.loss.trans (mul_le_mul_of_nonneg_left hS hd.le)
      have e := mul_le_mul_of_nonneg_left sw (by positivity : 0 ≤ 2*(R.k:ℝ)/R.L*R.m^2)
      linarith only [d,e,hD x hx]
    obtain ⟨j,hj,hj'⟩ := good_group R.L δ _ hd np (fun j => ((B j).card:ℝ)) _
      (fun _ => by positivity) (by rw [group_sizes]; exact_mod_cast cs) lo
    exact ⟨(j,fun g => A.run (v x) g),hx,h,hj,hj',fun _ => rfl⟩)
  let Z' := Z (j,w)
  have good (x) (hx : Z' x) : Safe s F B (a x) R.m R.t R.z x := not_not.mp hx.2.1
  obtain ⟨q,eq,eq'⟩ := reduce_chart p A C (B j) hc (sub j) s H (by
    intro g hg hn
    by_cases h : R.r < ((F g).card:ℝ)
    · exact Or.inr (mem_filter.mpr ⟨hg,h⟩)
    exact Or.inl (mem_filter.mpr ⟨hg,lt_of_lt_of_le (by decide : 0 < 2) (hn.trans (card_le_card inter_subset_right)),le_of_not_gt h⟩))
    a ha hz he R.t Z' (fun _ hx => hx.1) (fun _ _ hx hy g hg =>
      (hx.2.2.2.2 ⟨g,hg⟩).trans (hy.2.2.2.2 ⟨g,hg⟩).symm) (fun x hx g hg => (good x hx).2 g hg j)
  refine ⟨Z',fun _ hx => hx.1,hj,q,eq ▸ (sub j).trans hc,?_,?_⟩
  · have ex : ∃ x, Z' x := by
      by_contra! hn; have : density Z' = 0 := by simp [density,flag,hn]
      exact (exp_pos (-u')).not_ge (hj.le.trans_eq this)
    obtain ⟨x,hx⟩ := ex
    have h : (p.S.card:ℝ) ≤ 4*R.L*((B j).card:ℝ) := hx.2.2.1
    rw [eq]
    linarith only [hS,mul_le_mul_of_nonneg_right h hu.le,mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg (α:=ℝ) (B j).card)]
  · intro x hx; rw [eq',eq]; exact hx.2.2.2.1

#print axioms peel
end AlignedCells
