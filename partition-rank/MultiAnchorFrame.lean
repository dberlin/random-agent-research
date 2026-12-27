module

public import MultiAnchorEntropy

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {I W F : Type*} {n : I → ℕ} [Field F] [Fintype W] [DecidableEq W]

def mask (B : Frame W F) (S : Finset W) := B.op (fun l => if l ∈ S then 1 else 0)

theorem mask_rank (B : Frame W F) (S : Finset W) : (mask B S).rank = S.card := by
  have e := congrArg Matrix.det B.inv
  rw [det_mul,det_one] at e
  rw [mask,Frame.op,rank_mul_eq_left_of_det_ne_zero _ _ (right_ne_zero_of_mul (e.trans_ne one_ne_zero)),
    rank_mul_eq_right_of_det_ne_zero _ _ (left_ne_zero_of_mul (e.trans_ne one_ne_zero)),rank_diagonal]
  simp

theorem mask_entry (B : Frame W F) (S : Finset W) (u v : W) :
    mask B S u v = ∑ l ∈ S, B.C u l * B.D l v := by
  rw [mask,Frame.entry]
  simp [ite_mul]

theorem mask_refine {J : Type*} [Fintype J] (B B' : Frame W F) (S S' : Finset W) (f f' : W → J → F)
    (e : mask B S = mask B' S') (same : ∀ j, B.op (fun l => f l j) = B'.op (fun l => f' l j))
    (x : J → F) : mask B (S.filter fun l => f l = x) = mask B' (S'.filter fun l => f' l = x) := by
  let g : (Option J → F) → F := fun a => if (fun j => a (some j)) = x then 1 else 0
  have h := B.blind B' (fun l j => j.elim 0 (f l)) (fun l j => j.elim 0 (f' l)) none
    (by intro j hj; cases j with | none => contradiction | some j => exact same j) g
    (by intro a b hab; unfold g; rw [show (fun j => a (some j)) = (fun j => b (some j)) from
        funext fun j => hab _ (by simp)])
  have eq := congrArg₂ (· * ·) e h
  unfold mask at eq ⊢
  rw [← Frame.mul,← Frame.mul] at eq
  simpa [Function.comp_def,g,ite_mul,ite_and] using! eq

variable [DecidableEq I]

def place (s : Finset I) (p : Cell n) : Cell n :=
  (fun i => if i ∈ s then p.1 i else none,fun i => if i ∈ s then p.2 i else none)

def axis (T : Tensor n W F) (i : I) : Array (Fin (n i)) W F := fun x y =>
  T (Function.update (base n).1 i x,Function.update (base n).2 i y)

omit [Field F] [Fintype W] [DecidableEq W] in
theorem place_one (T : Tensor n W F) (p : Cell n) (i : I) :
    T (place {i} p) = axis T i (p.1 i) (p.2 i) := by
  unfold axis; congr 1; apply Prod.ext <;> funext j <;> by_cases h : j = i
  all_goals first | subst j; simp [place] | simp [place,h,base]

def Ready (T : Tensor n W F) (s : Finset I) (P : Matrix W W F) :=
  ∀ z : Cut n, ∃ (B : Frame W F) (S : Finset W), P = mask B S ∧
    ∀ i ∈ s, ∃ f : W → Fin (n i) → F, ∀ x y, Side (z i) true x → Side (z i) false y →
      axis T i x y = B.op (fun l => value f x l * value f y l)

def Splits (T : Tensor n W F) := T (base n) = 1 ∧
  ∀ (s : Finset I) (i : I), i ∉ s → ∀ p, clear p →
    T (place (insert i s) p) = axis T i (p.1 i) (p.2 i) * T (place s p)

variable [Fintype I]

omit [DecidableEq I] [DecidableEq W] in
theorem Presents.right {T : Tensor n W F} {R : Cell n → Prop} {t : ℕ} (h : Presents T R t)
    (A : Matrix W W F) : Presents (fun p => T p * A) R t := by
  obtain ⟨w,e⟩ := h
  refine ⟨fun l => {w l with d := fun v => ∑ k, (w l).d k * A k v},?_⟩
  intro p hp u v
  simp only [Matrix.mul_apply,e p hp,Term.eval,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem normalized {T : Tensor n W F} (h : Full T) :
    ∃ (U : Tensor n W F) (A : Matrix W W F), T = (fun p => U p * A) ∧
      Splits U ∧ Ready U univ 1 := by
  let A := T (base n)
  let U : Tensor n W F := fun p => T p * A⁻¹
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr h.1
  have one : U (base n) = 1 := Matrix.mul_nonsing_inv _ unit
  have box (z : Cut n) : ∃ (B : Frame W F) (f : ∀ i, W → Fin (n i) → F),
      ∀ p, insideBox z p → U p = B.op (fun l => ∏ i, value (f i) (p.1 i) l * value (f i) (p.2 i) l) := by
    have b := ((boxes_iff T).mp (disjoint_spec T) z).right A⁻¹
    rw [h.eq] at b
    obtain ⟨w,e⟩ := b
    let a := w ∘ Fintype.equivFin W
    let coeff (l : W) (p : Cell n) := ∏ i, (a l).a i (p.1 i) * (a l).b i (p.2 i)
    have eq (p) (hp : insideBox z p) (u v) : U p u v = ∑ l, coeff l p * (a l).c u * (a l).d v :=
      (e p hp u v).trans (Equiv.sum_comp (Fintype.equivFin W) (fun l => (w l).eval univ p u v)).symm
    let C := Matrix.of fun u l => coeff l (base n) * (a l).c u
    let D := Matrix.of fun l => (a l).d
    have inv : C * D = 1 := by
      ext u v; rw [← one,eq (base n) (fun _ => ⟨trivial,trivial⟩)]; rfl
    have nz (l) : coeff l (base n) ≠ 0 := by
      intro zero
      have bad := congrArg (fun M : Matrix W W F => M l l) (mul_eq_one_comm.mp inv)
      simp [C,Matrix.mul_apply,zero] at bad
    let f (i : I) (l : W) (j : Fin (n i)) := if z i j then
      (a l).a i (some j) / (a l).a i none else (a l).b i (some j) / (a l).b i none
    refine ⟨⟨C,D,inv⟩,f,?_⟩
    intro p hp; ext u v; rw [eq p hp,Frame.entry]
    apply sum_congr rfl; intro l _
    have factor (i : I) : value (f i) (p.1 i) l * value (f i) (p.2 i) l *
        ((a l).a i none * (a l).b i none) = (a l).a i (p.1 i) * (a l).b i (p.2 i) := by
      have zero : (a l).a i none * (a l).b i none ≠ 0 := (prod_ne_zero_iff.mp (nz l)) i (mem_univ i)
      have ha := left_ne_zero_of_mul zero
      have hb := right_ne_zero_of_mul zero
      obtain ⟨hx,hy⟩ := hp i
      cases ex : p.1 i <;> cases ey : p.2 i <;>
        simp only [ex,ey,Side] at hx hy <;> simp [value,f,hx,hy] <;> field_simp
    have prodEq : (∏ i, value (f i) (p.1 i) l * value (f i) (p.2 i) l) * coeff l (base n) =
        coeff l p := by
      unfold coeff
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => factor i
    simp only [C,D,of_apply,← mul_assoc,prodEq]
  refine ⟨U,A,funext fun p => by simp only [U,mul_assoc,Matrix.nonsing_inv_mul _ unit,mul_one],
    ⟨one,?_⟩,?_⟩
  · intro s i hi p hp
    obtain ⟨z,hz⟩ := select_cut hp
    obtain ⟨B,f,hf⟩ := box z
    have sub (q : Finset I) : U (place q p) = B.op (fun l => ∏ j ∈ q,
        value (f j) (p.1 j) l * value (f j) (p.2 j) l) := by
      have inq : insideBox z (place q p) := by
        intro j
        by_cases hj : j ∈ q
        · simpa [place,hj] using hz j
        · simp [place,hj,Side]
      rw [hf _ inq]
      congr 1; funext l
      exact (prod_subset (subset_univ q) (f := fun j => value (f j) ((place q p).1 j) l *
        value (f j) ((place q p).2 j) l) (by intro j _ hj; simp [place,hj,value])).symm.trans
        (prod_congr rfl fun j hj => by simp [place,hj])
    rw [← place_one,sub,sub,sub,← Frame.mul]
    simp [prod_insert hi]
  · intro z
    obtain ⟨B,f,hf⟩ := box z
    refine ⟨B,univ,by simp [mask,Frame.one],fun i _ => ⟨f i,?_⟩⟩
    intro x y hx hy
    let p : Cell n := (Function.update (base n).1 i x,Function.update (base n).2 i y)
    have hp : insideBox z p := by
      intro j; by_cases hj : j = i
      · subst j; simpa [p] using And.intro hx hy
      · simp [p,hj,base,Side]
    change U p = _
    rw [hf p hp]; congr 1; funext l
    rw [prod_eq_single i]
    · simp [p]
    · intro j _ hj; simp [p,hj,base,value]
    · simp

end Anchor.Multi
end
