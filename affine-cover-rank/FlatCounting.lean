import FlatMatching

/-! Weighted interpolation on ordered triples. The residual price `z`
determines the agreement threshold needed for a profitable correction. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {I : Type*} [Fintype I] {n w : ℕ} {p : I → ℝ} {U : I → Space n} {T R : ℝ}

def avg (p : I → ℝ) (f : I → ℝ) : ℝ := ∑ i, p i * f i
lemma avg_add (p : I → ℝ) (f g : I → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by simp [avg,mul_add,sum_add_distrib]
lemma avg_sub (p : I → ℝ) (f g : I → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by simp [avg,mul_sub,sum_sub_distrib]
lemma avg_mul (p : I → ℝ) (a : ℝ) (f : I → ℝ) :
    avg p (fun i => a * f i) = a * avg p f := by
  rw [avg,avg,mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
lemma avg_comm (p : I → ℝ) (f : I → I → ℝ) :
    avg p (fun i => avg p (f i)) = avg p (fun j => avg p (fun i => f i j)) := by
  simp only [avg,mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma Spread.const (h : Spread U T p) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg,← sum_mul,h.mass,one_mul]
lemma Spread.mono (h : Spread U T p) {f g : I → ℝ} (e : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (h.nn i)

private lemma charge (S D : Finset (Cube n)) (L : Space n) :
    ∃ A ⊆ S, (A.card : ℝ) ≤ bits D L ∧ ∀ x ∈ S, Isolated S L x → x ∉ A →
      ∀ y ∈ D, y+x ∈ L → Isolated D L y := by
  classical
  let A := S.filter fun x => Isolated S L x ∧ ∃ y ∈ bad D L, y+x ∈ L
  refine ⟨A,filter_subset _ _,?_,fun x hx hi hn y hy he => by
    by_contra h; exact hn (mem_filter.mpr ⟨hx,hi,y,mem_bad.mpr ⟨hy,h⟩,he⟩)⟩
  have ex (x : A) := (mem_filter.mp x.property).2.2
  choose f hf he using ex
  have hinj : Function.Injective (fun x : A => (⟨f x,hf x⟩ : bad D L)) := by
    intro x y h
    have e : f x = f y := congrArg Subtype.val h
    apply Subtype.ext
    exact (mem_filter.mp y.property).2.1 _ (mem_filter.mp x.property).1
      (plus_mem (by rw [add_comm,← e]; exact he x) (he y))
  refine le_trans ?_ (bad_bits D L)
  simpa only [Fintype.card_coe] using Nat.cast_le (α := ℝ) |>.mpr (Fintype.card_le_of_injective _ hinj)

variable {f : Cube n → ℝ} {b : I → Cube n}

def Hit {A : Space n} {d : Cube n} (a : Rep f A d) (u : Cube n) (c : ℝ) :=
  ∃ z ∈ wsupp a.g, z+u ∈ A ∧ c = walsh a.g z * chi (z+u) d

def coeff {A : Space n} {d : Cube n} (a : Rep f A d) (x u : Cube n) :=
  walsh a.g x * chi (x+u) d

variable (a : ∀ i, Rep f (U i) (b i))
private def hits (i j k : I) := by
  classical
  exact (wsupp (a i).g).filter fun x => Hit (a k) (lift (a j) (U i) x)
    (coeff (a i) x (lift (a j) (U i) x))

private def gaps (i j k : I) := bits (wsupp (a i).g) (U i ⊔ U j ⊔ U k)
private def penalty (i j k : I) : ℝ := (sp (a i).g : ℝ) *
  ((dim (U j ⊓ U i) : ℝ) + dim (U k ⊓ (U i ⊔ U j)))

omit [Fintype I] in
private lemma count (i j k : I) :
    (sp (a i).g : ℝ) ≤ (hits a i j k).card + penalty a i j k +
      gaps a i j k + gaps a j i k + gaps a k i j := by
  classical
  let L := U i ⊔ U j ⊔ U k
  let S (u : I) := wsupp (a u).g
  have hp : 0 ≤ penalty a i j k := by unfold penalty; positivity
  by_cases h : U j ⊓ U i = ⊥ ∧ U k ⊓ (U i ⊔ U j) = ⊥
  · obtain ⟨A,_,ha,ja⟩ := charge (S i) (S j) L
    obtain ⟨B,_,hb,kb⟩ := charge (S i) (S k) L
    have sub : S i ⊆ hits a i j k ∪ bad (S i) L ∪ A ∪ B := by
      intro x hx
      simp only [mem_union]
      by_cases he : Isolated (S i) L x
      · by_cases hxA : x ∈ A
        · exact .inl (.inr hxA)
        by_cases hxB : x ∈ B
        · exact .inr hxB
        refine .inl (.inl (.inl (mem_filter.mpr ⟨hx,?_⟩)))
        exact triple_match (a i) (a j) (a k) (by rw [inf_comm]; exact h.1) h.2 hx he
          (ja x hx he hxA) (kb x hx he hxB)
      exact .inl (.inl (.inr (mem_bad.mpr ⟨hx,he⟩)))
    have hc : ((S i).card : ℝ) ≤ (hits a i j k).card + ((bad (S i) L).card : ℝ) + A.card + B.card := by
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    unfold gaps
    rw [sup_comm (U j) (U i),sup_assoc (U k),sup_comm (U k)]
    change ((S i).card : ℝ) ≤ _ + bits (S k) L
    linarith only [hc,hp,ha,hb,bad_bits (S i) L]
  have hn : (1:ℝ) ≤ (dim (U j ⊓ U i) : ℝ) + dim (U k ⊓ (U i ⊔ U j)) := by
    have pos (A : Space n) (he : A ≠ ⊥) : 1 ≤ dim A := by
      change 0 < dim A
      simpa only [dim,finrank_bot] using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr he)
    norm_cast
    by_cases e : U j ⊓ U i = ⊥
    · have := pos _ (show U k ⊓ (U i ⊔ U j) ≠ ⊥ from fun he => h ⟨e,he⟩); omega
    · have := pos _ e; omega
  have lower : (sp (a i).g : ℝ) ≤ penalty a i j k := le_mul_of_one_le_right (by positivity) hn
  have ge (u v z : I) : 0 ≤ gaps a u v z := bits_nonneg _ _
  linarith only [lower, ge i j k, ge j i k, ge k i j, Nat.cast_nonneg (α := ℝ) (hits a i j k).card]

private lemma amount (h : Spread U T p) (hw : ∀ i, dim (U i) ≤ w)
    (hr : ∀ i, (sp (a i).g : ℝ) ≤ R) (i : I) :
    T * avg p (fun j => avg p (gaps a i j)) ≤ (2 * logb 2 R + 3*w) * sp (a i).g ∧
    T * avg p (fun j => avg p (penalty a i j)) ≤ (3*w : ℝ) * sp (a i).g := by
  let S := wsupp (a i).g
  have d (j : I) : (dim (U i ⊔ U j) : ℝ) ≤ 2*w := by
    exact_mod_cast (show dim (U i ⊔ U j) ≤ 2*w by
      have := dim_mod (U i) (U j); have := hw i; have := hw j; omega)
  have wi : (dim (U i) : ℝ) ≤ w := by exact_mod_cast hw i
  have hr' : (S.card : ℝ) ≤ R := hr i
  have e0 : bits S (U i) = 0 := bits_zero ((a i).apart)
  have e1 := h.increment S (U i) hr'
  rw [e0] at e1
  simp only [sub_zero] at e1
  constructor
  · have e2 (j : I) : T * (avg p (gaps a i j) - bits S (U i ⊔ U j)) ≤
        S.card * (logb 2 R + 2*w) := by
      have e := h.increment S (U i ⊔ U j) hr'
      rw [← h.const (bits S (U i ⊔ U j)),← avg_sub]
      exact e.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (d j)) (by positivity))
    have e := h.mono e2
    rw [avg_mul,avg_sub,h.const] at e
    change T * avg p (fun j => bits S (U i ⊔ U j)) ≤ _ at e1
    change _ ≤ _ * (S.card : ℝ)
    linarith only [e,e1,mul_le_mul_of_nonneg_left wi (Nat.cast_nonneg (α := ℝ) S.card)]
  · have e (j : I) : T * avg p (penalty a i j) ≤
        (sp (a i).g : ℝ) * (T * dim (U j ⊓ U i) + 2*w) := by
      unfold penalty; rw [avg_mul,avg_add,h.const,mul_left_comm, mul_add T]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((h.cap _).trans (d j))) (by positivity)
    have e' := h.mono e
    rw [avg_mul,avg_mul,avg_add,avg_mul,h.const] at e'
    have e'' := (h.cap (U i)).trans wi
    change T * avg p (fun j => (dim (U j ⊓ U i) : ℝ)) ≤ _ at e''
    linarith only [e',mul_le_mul_of_nonneg_left e'' (Nat.cast_nonneg (α := ℝ) (sp (a i).g))]

/-- The cancellation probability exceeds `(z+1)/(2z)`, in particular
`3/4` at price two and `9/16` at price eight. -/
theorem frequent (h : Spread U T p) (hw : ∀ i, dim (U i) ≤ w)
    (hr : ∀ i, (sp (a i).g : ℝ) ≤ R) {z : ℝ} (hz : 0 < z)
    (ht : 12*z*logb 2 R + 24*z*w < (z-1)*T)
    (hn : 0 < avg p (fun i => (sp (a i).g : ℝ))) :
    ∃ u c, c ≠ 0 ∧ z+1 < 2*z * avg p (fun k => @ite ℝ (Hit (a k) u c) (Classical.propDecidable _) 1 0) := by
  classical
  by_contra! hno
  let m (i : I) := (sp (a i).g : ℝ)
  have hh (i j : I) : 2*z * avg p (fun k => ((hits a i j k).card : ℝ)) ≤ (z+1) * m i := by
    let u := lift (a j) (U i)
    let c := fun x => coeff (a i) x (u x)
    have e (x) (hx : x ∈ wsupp (a i).g) := hno (u x) (c x)
      (mul_ne_zero (mem_filter.mp hx).2 (chi_ne _ _))
    unfold hits avg
    simp_rw [← sum_boole,mul_sum]
    rw [sum_comm]
    have h' := sum_le_sum (s := wsupp (a i).g) e
    rw [sum_const,nsmul_eq_mul,mul_comm _ (z+1)] at h'
    simp only [avg,mul_sum] at h'
    exact h'
  have upper := h.mono fun i => h.mono fun j => hh i j
  simp only [avg_mul,h.const] at upper
  have lower := h.mono fun i => h.mono fun j => h.mono fun k => count a i j k
  simp only [h.const,avg_add] at lower
  have swap : avg p (fun i => avg p (fun j => avg p (gaps a j i))) =
      avg p (fun i => avg p (fun j => avg p (gaps a i j))) := avg_comm p (fun i j => avg p (gaps a j i))
  have cycle : avg p (fun i => avg p (fun j => avg p (fun k => gaps a k i j))) =
      avg p (fun i => avg p (fun j => avg p (gaps a i j))) := by
    simp_rw [show ∀ i, avg p (fun j => avg p (fun k => gaps a k i j)) =
      avg p (fun k => avg p (gaps a k i)) from fun i => avg_comm p (fun j k => gaps a k i j)]
    exact avg_comm p (fun i k => avg p (gaps a k i))
  have ge := h.mono fun i => (amount a h hw hr i).1
  have pe := h.mono fun i => (amount a h hw hr i).2
  rw [avg_mul,avg_mul] at ge pe
  have lo := mul_le_mul_of_nonneg_left lower h.pos.le
  have up := mul_le_mul_of_nonneg_left upper h.pos.le
  have sw := congrArg (fun x => T*x) swap
  have cy := congrArg (fun x => T*x) cycle
  have lt := mul_lt_mul_of_pos_right ht hn
  unfold m at up
  linarith only [mul_le_mul_of_nonneg_left lo hz.le,up,lt,
    congrArg (z * ·) sw,congrArg (z * ·) cy,
    mul_le_mul_of_nonneg_left ge hz.le,mul_le_mul_of_nonneg_left pe hz.le]

end
end AffineCoverRank.Flats
