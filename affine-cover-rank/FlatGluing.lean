import FlatCounting

/-! The interpolation objective and elimination of the residual by mere coverage. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n w : ℕ} {I : Type*} [Fintype I] {U : I → Space n} {b : I → Cube n}
  {T M : ℝ} {p : I → ℝ}

lemma sp_sub (f g : Cube n → ℝ) : sp (f-g) ≤ sp f + sp g := by
  rw [sub_eq_add_neg]
  refine (sp_add_le _ _).trans_eq ?_
  simp [sp,wsupp,walsh,sum_neg_distrib]; rfl

lemma zero_of_sp {f : Cube n → ℝ} (h : sp f = 0) : f = 0 := by
  have h' : wsupp f = ∅ := card_eq_zero.mp h
  have hz (x) : walsh f x = 0 := by
    by_contra hn
    have : x ∈ wsupp f := mem_filter.mpr ⟨mem_univ _,hn⟩
    simp [h'] at this
  funext x
  have hi := walsh_inversion f x
  simp only [hz,zero_mul,sum_const_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (by positivity)

private def atom (u : Cube n) (c : ℝ) (x : Cube n) := c / 2^n * chi u x
private lemma atom_walsh (u : Cube n) (c : ℝ) (x : Cube n) :
    walsh (atom u c) x = if u = x then c else 0 := by
  simp only [walsh,atom,mul_assoc,← chi_add_left,← mul_sum,sum_chi,add_eq_zero_iff_eq']
  split <;> field_simp
  ring
private lemma atom_le (u : Cube n) (c : ℝ) : sp (atom u c) ≤ 1 := by
  suffices wsupp (atom u c) ⊆ {u} from (card_le_card this).trans (by simp)
  intro x hx
  by_contra h
  have e : u ≠ x := Ne.symm (mt mem_singleton.mpr h)
  exact (mem_filter.mp hx).2 (by simp [atom_walsh,e])

private lemma gain {r : Cube n → ℝ} {A : Space n} {d : Cube n} (a : Rep r A d)
    (u : Cube n) (c : ℝ) :
    (localSp (r-atom u c) A d : ℝ) + 2 * (@ite ℝ (Hit a u c) (Classical.propDecidable _) 1 0) ≤
      sp a.g + (1:ℝ) := by
  classical
  split
  · next h =>
    obtain ⟨z,hz,he,rfl⟩ := h
    have e : localSp (r-atom u (walsh a.g z * chi (z+u) d)) A d ≤
        sp (a.g - atom z (walsh a.g z)) := by
      apply local_le
      intro x hx
      rw [Pi.sub_apply,Pi.sub_apply,a.agree x hx,atom,atom,chi_add_left,
        ← chi_flat he hx]
      have eq := chi_mul_self u x
      field_simp; ring_nf; nlinarith [congrArg (fun q => walsh a.g z * chi z x * q) eq]
    have sub : wsupp (a.g - atom z (walsh a.g z)) ⊆ (wsupp a.g).erase z := by
      intro y hy
      have hy' := (mem_filter.mp hy).2
      rw [show walsh (a.g - atom z (walsh a.g z)) y = walsh a.g y - walsh (atom z (walsh a.g z)) y
        by simp [walsh,sub_mul,sum_sub_distrib],atom_walsh] at hy'
      by_cases h : z = y
      · subst y; simp at hy'
      exact mem_erase.mpr ⟨Ne.symm h,mem_filter.mpr ⟨mem_univ _,by simpa [h] using hy'⟩⟩
    have hc := e.trans (card_le_card sub)
    rw [card_erase_of_mem hz] at hc
    have hp := card_pos.mpr ⟨z,hz⟩
    norm_num; norm_cast; unfold sp; omega
  · have he : localSp (r - atom u c) A d ≤ sp (a.g - atom u c) :=
      local_le fun x hx => by rw [Pi.sub_apply,Pi.sub_apply,a.agree x hx]
    rw [mul_zero,add_zero]
    exact_mod_cast he.trans ((sp_sub _ _).trans (Nat.add_le_add_left (atom_le u c) _))

private def obj (z : ℝ) (U : I → Space n) (b : I → Cube n) (p : I → ℝ) (f g : Cube n → ℝ) :=
  (sp g : ℝ) + z * avg p (fun i => (localSp (f-g) (U i) (b i) : ℝ))

private lemma minimize_finite {α β : Type*} [Nonempty α] [Finite β] (counts : α → β) (F : β → ℝ) :
    ∃ g, ∀ q, F (counts g) ≤ F (counts q) := by
  classical
  let _ := Fintype.ofFinite β
  obtain ⟨g⟩ := ‹Nonempty α›
  obtain ⟨x,hx,he⟩ := exists_min_image (univ.filter fun z => z ∈ Set.range counts) F
    ⟨counts g,mem_filter.mpr ⟨mem_univ _,g,rfl⟩⟩
  obtain ⟨a,rfl⟩ := (mem_filter.mp hx).2
  exact ⟨a,fun q => he _ (mem_filter.mpr ⟨mem_univ _,q,rfl⟩)⟩

private lemma minimize (z : ℝ) (U : I → Space n) (b : I → Cube n) (p : I → ℝ) (f : Cube n → ℝ) :
    ∃ g, ∀ q, obj z U b p f g ≤ obj z U b p f q := by
  classical
  let N := Fintype.card (Cube n)
  let counts (g : Cube n → ℝ) : Fin (N+1) × (I → Fin (N+1)) :=
    (⟨sp g,Nat.lt_succ_of_le (card_le_univ _)⟩,fun i =>
      ⟨localSp (f-g) (U i) (b i),Nat.lt_succ_of_le ((local_self _ _ _).trans (card_le_univ _))⟩)
  let F (v : Fin (N+1) × (I → Fin (N+1))) := (v.1.val : ℝ) + z * avg p (fun i => ((v.2 i).val : ℝ))
  exact minimize_finite counts F

lemma local_sub (f g : Cube n → ℝ) (A : Space n) (d : Cube n) :
    localSp (f-g) A d ≤ localSp f A d + sp g := by
  exact (sp_sub (fun x => f (inc (perp A) x + d)) (fun x => g (inc (perp A) x + d))).trans
    (Nat.add_le_add_left (local_self g A d) _)

private lemma zero_flat {r : Cube n → ℝ} {A : Space n} {d : Cube n}
    (h : localSp r A d = 0) (x) (hx : x+d ∈ perp A) : r x = 0 := by
  have eq := zero_of_sp (f := fun y => r (inc (perp A) y + d)) h
  rw [← inc_range (perp A)] at hx
  obtain ⟨y,hy⟩ := hx
  simpa [hy,add_assoc,add_self_cube] using congrFun eq y

private lemma vanish (h : Spread U T p) (b : I → Cube n) (f : Cube n → ℝ)
    (hz : ∀ i, 0 < p i → ∀ x, x+b i ∈ perp (U i) → f x = 0)
    {R : ℝ} (hr : (sp f : ℝ) ≤ R) (ht : logb 2 R < T) : f = 0 := by
  have h0 : bits (wsupp f) ⊥ = 0 := by
    apply bits_zero
    intro x _ y _ he
    exact (add_eq_zero_iff_eq' y x).mp he
  have e := h.increment (wsupp f) ⊥ hr
  simp only [bot_sup_eq,h0,sub_zero,show dim (⊥ : Space n) = 0 by simp [dim],Nat.cast_zero,add_zero] at e
  have lower : (sp f : ℝ) ≤ ∑ i, p i * bits (wsupp f) (U i) := by
    rw [← h.const (sp f : ℝ),avg]
    refine sum_le_sum fun i _ => ?_
    rcases (h.nn i).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (vanishing_bits _ _ _ (hz i he)) he.le
  apply zero_of_sp
  by_contra hn
  have hp : 0 < (sp f : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  change _ ≤ (sp f : ℝ) * logb 2 R at e
  linarith only [mul_lt_mul_of_pos_right ht hp,mul_le_mul_of_nonneg_left lower h.pos.le,e]

/-- A spread subfamily interpolates the entire cover, without a covering probability. -/
theorem spread_gluing (h : Spread U T p) (hw : ∀ i, dim (U i) ≤ w)
    (f : Cube n → ℝ) (hs : ∀ i, (localSp f (U i) (b i) : ℝ) ≤ M)
    (cover : ∀ x, ∃ A : Space n, dim A ≤ w ∧ (localSp f A x : ℝ) ≤ M)
    {z : ℝ} (hz : 1 < z) (hm : 1 ≤ M)
    (ht : 12*z*logb 2 ((z+1)*M) + 24*z*w < (z-1)*T) : (sp f : ℝ) ≤ z*M := by
  classical
  have hz' : 0 < z := by linarith
  obtain ⟨g,hg⟩ := minimize z U b p f
  let r := f-g
  let a (i : I) := (hasRep r (U i) (b i)).some
  let m (i : I) := (sp (a i).g : ℝ)
  have em (i : I) : m i = localSp (f-g) (U i) (b i) := by unfold m; rw [(a i).count]
  have eobj : obj z U b p f g = (sp g : ℝ) + z * avg p m := by
    rw [show m = fun i => (localSp (f-g) (U i) (b i) : ℝ) from funext em]; rfl
  have upper : (sp g : ℝ) ≤ z*M := by
    have e := hg 0
    rw [eobj,obj,sub_zero,show sp (0 : Cube n → ℝ) = 0 by simp [sp,wsupp,walsh],Nat.cast_zero] at e
    have e' := h.mono hs
    rw [h.const] at e'
    have en : 0 ≤ avg p m := sum_nonneg fun i _ => mul_nonneg (h.nn i) (Nat.cast_nonneg _)
    linarith only [e,mul_le_mul_of_nonneg_left e' hz'.le,mul_nonneg hz'.le en]
  have bound (A : Space n) (d : Cube n) (he : (localSp f A d : ℝ) ≤ M) :
      (localSp r A d : ℝ) ≤ (z+1)*M := by
    have aux : (localSp r A d : ℝ) ≤ localSp f A d + (sp g : ℝ) := by
      exact_mod_cast local_sub f g A d
    linarith only [aux,upper,he]
  have zero : avg p m ≤ 0 := by
    by_contra! hn
    have hr (i : I) : (sp (a i).g : ℝ) ≤ (z+1)*M := by rw [(a i).count]; exact bound _ _ (hs i)
    obtain ⟨u,c,_,hf⟩ := frequent a h hw hr hz' ht hn
    have eg := h.mono fun i => gain (a i) u c
    rw [avg_add,avg_mul,avg_add,h.const] at eg
    have e := hg (g+atom u c)
    rw [eobj,obj,← sub_sub] at e
    have eq : (sp (g+atom u c) : ℝ) ≤ (sp g : ℝ) + 1 := by
      exact_mod_cast (sp_add_le _ _).trans (Nat.add_le_add_left (atom_le u c) _)
    unfold m r at *
    linarith only [e,mul_le_mul_of_nonneg_left eg hz'.le,hf,eq]
  have localZero (i : I) (hi : 0 < p i) : localSp r (U i) (b i) = 0 := by
    by_contra hn
    have hi' : 0 < m i := by
      unfold m; rw [(a i).count]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact zero.not_gt (sum_pos' (fun j _ => mul_nonneg (h.nn j) (Nat.cast_nonneg _))
      ⟨i,mem_univ _,mul_pos hi hi'⟩)
  suffices f = g by rwa [this]
  funext x
  obtain ⟨A,ha,he⟩ := cover x
  let V := mask A x
  have hs' : (sp (r*V) : ℝ) ≤ (z+1)*M * 2^w := by
    let q := (hasRep r A x).some
    have eq : r*V = q.g*V := by
      funext y; simp only [Pi.mul_apply,V,mask]
      split
      · next h' => rw [q.agree y h']
      · simp
    rw [eq]
    have hq : (sp q.g : ℝ) ≤ (z+1)*M := by rw [q.count]; exact bound _ _ he
    have hv : (sp V : ℝ) ≤ 2^w := by
      exact_mod_cast (mask_sp A x).trans (Nat.pow_le_pow_right (by norm_num) ha)
    exact (Nat.cast_le.mpr (sp_mul_le _ _)).trans (by rw [Nat.cast_mul]; gcongr)
  have ht' : logb 2 ((z+1)*M * 2^w) < T := by
    have hp : 0 < M := by linarith
    rw [logb_mul (by positivity) (by positivity),logb_pow,logb_self_eq_one (by norm_num)]
    have hd := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ (z+1)*M by nlinarith)
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hz.le)
    nlinarith only [ht,hd,Nat.cast_nonneg (α := ℝ) w,mul_nonneg hz'.le hd,
      mul_nonneg hz'.le (Nat.cast_nonneg (α := ℝ) w)]
  have e := vanish h b (r*V) (fun i hi y hy => by
    rw [Pi.mul_apply, zero_flat (localZero i hi) y hy,zero_mul]) hs' ht'
  exact sub_eq_zero.mp (by simpa [V,mask_at,r] using congrFun e x)

end
end AffineCoverRank.Flats
