module

public import GapBudget

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset MvPolynomial

variable {F K : Type*} [Field F] [Field K] {I W H J : Type} [Fintype J] {t r m : ℕ}

/-- One common label universe, with all collision entries unspecified. -/
def Boxes (T : (J → H) → F) (t : ℕ) : Prop :=
  ∀ X : J → Set H, Pairwise (fun i j => Disjoint (X i) (X j)) →
    ∃ a : Fin t → J → H → F, ∀ x : J → H, (∀ j, x j ∈ X j) →
      T x = ∑ l, ∏ j, a l j (x j)

def Completion (T : (J → H) → F) (t : ℕ) : Prop :=
  ∃ a : Fin t → J → H → F, ∀ x : J → H, Function.Injective x →
    T x = ∑ l, ∏ j, a l j (x j)

def pure (a : Fin t → J → H → K) (x : J ↪ H) := ∑ l, ∏ j, a l j (x j)

def Closure (T : (J → H) → F) (t : ℕ) : Prop :=
  ∀ p : MvPolynomial (J ↪ H) (AlgebraicClosure F),
    (∀ a : Fin t → J → H → AlgebraicClosure F, eval (pure a) p = 0) →
    eval (fun x : J ↪ H => algebraMap F (AlgebraicClosure F) (T x)) p = 0

theorem Completion.closure {T : (J → H) → F} (h : Completion T t) : Closure T t := by
  obtain ⟨a,h⟩ := h
  intro p hp
  let φ := algebraMap F (AlgebraicClosure F)
  have eq : (fun x : J ↪ H => φ (T x)) = pure (fun l j i => φ (a l j i)) := by
    funext x; simp [h x x.injective,map_sum,map_prod,pure]
  rw [eq]; exact hp _

theorem complete_exists [Fintype H] [Nonempty J] (T : (J → H) → F) : ∃ s, Completion T s := by
  let z := Classical.arbitrary J
  let e := (Fintype.equivFin (J → H)).symm
  let g (x : J → H) (j : J) (v : H) := (if x j = v then (1:F) else 0) * (if j = z then T x else 1)
  refine ⟨_,g ∘ e,?_⟩
  intro x _
  refine Eq.trans ?_ (Equiv.sum_comp e (fun y => ∏ j, g y j (x j))).symm
  rw [sum_eq_single x]
  · simp [g]
  · intro y _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ i) (by simp [g,hi])
  · simp

abbrev Slot (m : ℕ) := Fin 4 ⊕ Fin m
abbrev Tags (I W : Type) (m : ℕ) := I ⊕ W ⊕ W ⊕ Fin m

def point (i j : I) (u v : W) : Slot m → Tags I W m :=
  Sum.elim ![Sum.inl i,Sum.inl j,Sum.inr (.inl u),Sum.inr (.inr (.inl v))]
    (fun x => .inr (.inr (.inr x)))

private theorem point_inj {i j : I} (ne : i ≠ j) (u v : W) :
    Function.Injective (point (m := m) i j u v) := by
  rintro (a|a) (b|b) <;> simp only [point,Sum.elim_inl,Sum.elim_inr]
  · fin_cases a <;> fin_cases b <;> simp [ne,Ne.symm ne]
  · fin_cases a <;> simp
  · fin_cases b <;> simp
  · simp

def extend (m : ℕ) (T : I → I → W → W → F) (x : Slot m → Tags I W m) : F :=
  if h : ∃ p : I × I × W × W, point p.1 p.2.1 p.2.2.1 p.2.2.2 = x then
    T h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2 else 0

theorem extend_point (T : I → I → W → W → F) (i j : I) (u v : W) :
    extend m T (point i j u v) = T i j u v := by
  unfold extend
  split_ifs with e
  · have h := e.choose_spec
    generalize e.choose = q at h ⊢
    have h0 := congrFun h (.inl 0)
    have h1 := congrFun h (.inl 1)
    have h2 := congrFun h (.inl 2)
    have h3 := congrFun h (.inl 3)
    simp [point] at h0 h1 h2 h3
    rw [h0,h1,h2,h3]
  · exact (e ⟨(i,j,u,v),rfl⟩).elim

private def axes (P Q : Set I) : Slot m → Set (Tags I W m) :=
  Sum.elim ![Sum.inl '' P,Sum.inl '' Q,Set.range (fun u => Sum.inr (.inl u)),
    Set.range (fun v => Sum.inr (.inr (.inl v)))] (fun x => {.inr (.inr (.inr x))})

private theorem axes_good (P Q : Set I) (h : Disjoint P Q) :
    Pairwise (fun i j => Disjoint (axes (m := m) (W := W) P Q i) (axes P Q j)) := by
  rw [Set.disjoint_left] at h
  rintro (a|a) (b|b) ne
  · fin_cases a <;> fin_cases b <;> simp [axes,Set.disjoint_left] at ne ⊢ <;> grind
  · fin_cases a <;> simp [axes,Set.disjoint_left]
  · fin_cases b <;> simp [axes]
  · simp [axes] at ne ⊢; exact ne

private def extra (a : Slot m → Tags I W m → K) := ∏ x, a (.inr x) (.inr (.inr (.inr x)))

private theorem point_prod (a : Slot m → Tags I W m → K) (i j : I) (u v : W) :
    ∏ k, a k (point i j u v k) =
      (a (.inl 0) (.inl i) * extra a) * a (.inl 1) (.inl j) *
        a (.inl 2) (.inr (.inl u)) * a (.inl 3) (.inr (.inr (.inl v))) := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_four]
  simp [point,extra]; ring

theorem boxes_restrict {T : I → I → W → W → F} (h : Boxes (extend m T) t) : CutBound T t := by
  intro P Q hd
  obtain ⟨a,ha⟩ := h _ (axes_good P Q hd)
  refine ⟨fun l i => a l (.inl 0) (.inl i) * extra (a l),fun l j => a l (.inl 1) (.inl j),
    fun l u => a l (.inl 2) (.inr (.inl u)),fun l v => a l (.inl 3) (.inr (.inr (.inl v))),?_⟩
  intro i hi j hj u v
  rw [← extend_point (m := m) T i j u v,ha]
  · simp only [point_prod]
  · rintro (x|x)
    · fin_cases x <;> simp [point,axes,hi,hj]
    · simp [point,axes]

theorem closure_restrict {T : I → I → W → W → F} (h : Closure (extend m T) t) : BorderAt T t := by
  let f (z : Specified I W) : Slot m ↪ Tags I W m :=
    ⟨point z.1.1.1 z.1.1.2 z.2.1 z.2.2,point_inj z.1.2 ..⟩
  intro p hp
  have ren (g : (Slot m ↪ Tags I W m) → AlgebraicClosure F) :
      eval g (rename f p) = eval (g ∘ f) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a i ha => simp [ha]
  have hh := h (rename f p) (by
    intro a
    rw [ren]
    have eq : pure a ∘ f = projectedWords (fun l i => a l (.inl 0) (.inl i) * extra (a l))
        (fun l j => a l (.inl 1) (.inl j)) (fun l u => a l (.inl 2) (.inr (.inl u)))
        (fun l v => a l (.inl 3) (.inr (.inr (.inl v)))) := by
      funext z
      simp only [Function.comp_apply,pure,projectedWords]
      apply sum_congr rfl
      intro l _
      exact point_prod (a l) z.1.1.1 z.1.1.2 z.2.1 z.2.2
    rw [eq]; exact hp _ _ _ _)
  rw [ren] at hh
  simp [f,Function.comp_def,extend_point] at hh
  exact hh

private def liftFactor (a b : I → F) (c d : W → F) : Slot m → Tags I W m → F :=
  Sum.elim ![Sum.elim a (fun _ => 0), Sum.elim b (fun _ => 0),
    Sum.elim (fun _ => 0) (Sum.elim c (fun _ => 0)),
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim d (fun _ => 0)))]
    (fun x y => if y = Sum.inr (.inr (.inr x)) then 1 else 0)

private theorem lift_point (a b : I → F) (c d : W → F) (x : Slot m → Tags I W m)
    (h : ∀ j, liftFactor a b c d j (x j) ≠ 0) :
    ∃ p : I × I × W × W, point p.1 p.2.1 p.2.2.1 p.2.2.2 = x := by
  have h₀ : ∃ i, x (.inl 0) = .inl i := by
    have := h (.inl 0); cases he : x (.inl 0) <;> simp [liftFactor,he] at this ⊢
  have h₁ : ∃ i, x (.inl 1) = .inl i := by
    have := h (.inl 1); cases he : x (.inl 1) <;> simp [liftFactor,he] at this ⊢
  have h₂ : ∃ u, x (.inl 2) = .inr (.inl u) := by
    have := h (.inl 2)
    rcases he : x (.inl 2) with i | (u|w) <;> simp [liftFactor,he] at this ⊢
  have h₃ : ∃ v, x (.inl 3) = .inr (.inr (.inl v)) := by
    have := h (.inl 3)
    rcases he : x (.inl 3) with i | (u|v|w) <;> simp [liftFactor,he] at this ⊢
  obtain ⟨i,hi⟩ := h₀; obtain ⟨j,hj⟩ := h₁; obtain ⟨u,hu⟩ := h₂; obtain ⟨v,hv⟩ := h₃
  refine ⟨(i,j,u,v),?_⟩
  funext z
  rcases z with z | z
  · fin_cases z <;> simp [point,hi,hj,hu,hv]
  · have hz := h (.inr z)
    simpa [point,liftFactor,eq_comm] using hz

theorem boxes_extend {T : I → I → W → W → F} (h : CutBound T t) : Boxes (extend m T) t := by
  intro X hd
  let P : Set I := {i | Sum.inl i ∈ X (.inl 0)}
  let Q : Set I := {i | Sum.inl i ∈ X (.inl 1)}
  have dis : Disjoint P Q := Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (hd (show (Sum.inl 0 : Slot m) ≠ .inl 1 by simp)) hi hj
  obtain ⟨a,b,c,d,e⟩ := h P Q dis
  refine ⟨fun l => liftFactor (a l) (b l) (c l) (d l),?_⟩
  intro x hx
  by_cases good : ∃ p : I × I × W × W, point p.1 p.2.1 p.2.2.1 p.2.2.2 = x
  · obtain ⟨⟨i,j,u,v⟩,rfl⟩ := good
    rw [extend_point,e i (hx (.inl 0)) j (hx (.inl 1))]
    apply sum_congr rfl
    intro l _
    rw [point_prod]
    simp [liftFactor,extra]
  · rw [extend,dite_eq_right good]
    symm
    apply sum_eq_zero; intro l _
    by_contra nz
    apply good
    exact lift_point (a l) (b l) (c l) (d l) _ fun j h0 =>
      nz (prod_eq_zero (mem_univ j) h0)

theorem higher {r : ℕ} (h : Result F r) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (T : (Slot m → H) → F) (b e : ℕ),
      IsLeast {s | Boxes T s} r ∧ IsLeast {s | Closure T s} b ∧
      IsLeast {s | Completion T s} e ∧ (r:ℝ)^(1+1/7000:ℝ) ≤ b ∧ b ≤ e := by
  obtain ⟨I,W,_,_,T,hc,he,hb,_⟩ := h
  let U := extend m T
  have ce := complete_exists U
  have be : ∃ s, Closure U s := ce.imp (fun _ h => h.closure)
  refine ⟨Tags I W m,inferInstance,U,Nat.find be,Nat.find ce,⟨boxes_extend hc,?_⟩,
    ⟨Nat.find_spec be,fun _ ht => Nat.find_min' be ht⟩,
    ⟨Nat.find_spec ce,fun _ ht => Nat.find_min' ce ht⟩,
    hb _ (closure_restrict (Nat.find_spec be)),Nat.find_min' be (Nat.find_spec ce).closure⟩
  exact fun _ ht => he _ (boxes_restrict ht)

end PureWords.Gap
end
