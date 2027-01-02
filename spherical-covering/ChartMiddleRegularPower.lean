module

public import ChartMiddleCost

@[expose] public section
namespace SphericalCovering.ChartMiddle.Regular
open ChartGaussian ChartGaussian.Moments ChartMiddle.Cost Finset

variable {n : ℕ} {p : Pattern} {v : Fin n → ℕ} {i : Fin n}

/-- A zero-padded list, independent of the order of the coordinates. -/
structure Shape (v : Fin n → ℕ) (p : Pattern) : Prop where
  positive : ∀ x ∈ p, 0 < x
  total : ∀ f : ℕ → ℝ, (∑ i, f (v i)) = (p.map f).sum + (n-p.length:ℝ)*f 0

lemma shape_of_perm (hp : ∀ x ∈ p, 0 < x)
    (he : (List.ofFn v).Perm (p ++ List.replicate (n-p.length) 0)) : Shape v p := by
  have hl := he.length_eq
  simp only [List.length_ofFn,List.length_append,List.length_replicate] at hl
  refine ⟨hp,fun f => ?_⟩
  have ht := (he.map f).sum_eq
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.map_append,List.sum_append,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_sub (by omega : p.length ≤ n)] using ht

lemma Shape.mem (s : Shape v p) (hi : v i ≠ 0) : v i ∈ p := by
  by_contra he
  let f : ℕ → ℝ := fun x => if x = v i then 1 else 0
  have hf : (p.map f).sum = 0 := List.sum_eq_zero (by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact ite_eq_right (by intro h; exact he (h ▸ hx)))
  have hh := s.total f
  rw [hf,show f 0 = 0 from ite_eq_right (Ne.symm hi),mul_zero,add_zero] at hh
  have hl := single_le_sum (f := fun j => f (v j)) (fun _ _ => by unfold f; split <;> norm_num)
    (mem_univ i)
  rw [hh] at hl
  norm_num [f] at hl

lemma Shape.empty (s : Shape v p) (h : ¬∃ i, v i ≠ 0) : p = [] := by
  push Not at h
  by_contra he
  have hh := s.total (fun j => j)
  simp only [h,Nat.cast_zero,sum_const_zero,mul_zero,add_zero,← Nat.cast_list_sum] at hh
  exact (show (0:ℝ) < p.sum by exact_mod_cast List.sum_pos p s.positive he).ne hh

lemma Shape.omit {v : Fin (n+1) → ℕ} (s : Shape v p) {i : Fin (n+1)} (hi : v i = 0) :
    Shape (omitAt v i) p := by
  refine ⟨s.positive,fun f => ?_⟩
  have hh := s.total f
  rw [Fin.sum_univ_succAbove _ i,hi,Nat.cast_succ] at hh
  unfold omitAt
  linarith only [hh]

def lower (p : Pattern) (e : ℕ) := if e = 1 then p.erase e else (e-1) :: p.erase e

lemma Shape.down (s : Shape v p) (hi : v i ≠ 0) :
    Shape (Moments.down v i) (lower p (v i)) := by
  have hm := s.mem hi
  have he := List.perm_cons_erase hm
  have hl : p.length = (p.erase (v i)).length+1 := he.length_eq
  have hp (x : ℕ) (hx : x ∈ p.erase (v i)) := s.positive x (List.mem_of_mem_erase hx)
  constructor
  · unfold lower; split
    · exact hp
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · omega
      · exact hp x hx
  intro f
  have eq (j : Fin n) : f (Moments.down v i j) =
      f (v j) + if j = i then f (v i-1)-f (v i) else 0 := by
    by_cases h : j = i <;> simp [h,Moments.down]
  rw [show (∑ j, f (Moments.down v i j)) = _ from Finset.sum_congr rfl (fun j _ => eq j),
    sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),s.total,(he.map f).sum_eq,hl]
  unfold lower
  split
  · next h => rw [h]; simp only [List.map_cons,List.sum_cons,Nat.cast_succ]; norm_num; ring
  · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]; ring

abbrev FamilyQ := ℕ → Bool → Pattern → Box
abbrev BaseQ := ℕ → Bool → Box

def zero : Box := ⟨0,0⟩
def sub (x y : Box) : Box := ⟨x.lo-y.hi,x.hi-y.lo⟩
def scale (r : ℚ) (x : Box) : Box := ⟨r*x.lo,r*x.hi⟩
def hull (x y : Box) : Box := ⟨min x.lo y.lo,max x.hi y.hi⟩

def join (f : ℕ → Box) : List ℕ → Box
  | [] => zero
  | [x] => f x
  | x::y::xs => hull (f x) (join f (y::xs))

def sumBox (n : ℕ) (p : Pattern) (f : ℕ → Box) : Box :=
  ⟨(p.map fun e => (f e).lo).sum + (n-p.length:ℚ)*(f 0).lo,
    (p.map fun e => (f e).hi).sum + (n-p.length:ℚ)*(f 0).hi⟩

def sourceQ (T : FamilyQ) (n : ℕ) (j : Bool) (p : Pattern) (e : ℕ) :=
  if e = 0 then sub (T n j p) (if j then T n false p else zero)
  else scale e (T (n+1) j (lower p e))

def run (b : BaseQ) (a : ℚ) : ℕ → FamilyQ
  | 0 => fun n j _ => b n j
  | d+1 => fun n j p => match n with
    | 0 => b 0 j
    | m+1 => if p = [] then b (m+1) j else
      join (fun e =>
        let q := lower p e
        let f := sourceQ (run b a d) m j q
        scale (1/(1-a)) (sub (f (e-1)) (scale (a/(1+m*a)) (sumBox (m+1) q f)))) p.dedup

noncomputable section
open ChartGaussian

def At (b : Box) (x : ℝ) : Prop := b.real.Contains x

variable {X Y : Box} {x y : ℝ} {a : ℚ}

lemma at_zero : At zero 0 := by simp [At,zero,Box.real,TestData.Enclosure.Contains]

lemma At.sub (hx : At X x) (hy : At Y y) : At (sub X Y) (x-y) := by
  unfold At Regular.sub Box.real TestData.Enclosure.Contains
  dsimp only; push_cast
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

lemma At.scale (hx : At X x) (ha : 0 ≤ (a:ℝ)) : At (scale a X) ((a:ℝ)*x) := by
  unfold At Regular.scale Box.real TestData.Enclosure.Contains
  dsimp only; push_cast
  exact ⟨mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hx.2 ha⟩

lemma at_join {f : ℕ → Box} {e : ℕ} (he : e ∈ p) (hx : At (f e) x) : At (join f p) x := by
  induction p with
  | nil => simp at he
  | cons y ys ih =>
    cases ys with
    | nil => simp only [List.mem_singleton] at he; subst y; exact hx
    | cons z zs =>
      rw [join]
      unfold At hull Box.real TestData.Enclosure.Contains
      dsimp only; push_cast
      rcases List.mem_cons.mp he with rfl|hh
      · exact ⟨min_le_of_left_le hx.1,le_max_of_le_left hx.2⟩
      · exact ⟨min_le_of_right_le (ih hh).1,le_max_of_le_right (ih hh).2⟩

lemma at_sum {f : ℕ → Box} {g : Fin n → ℝ} (hs : Shape v p)
    (h : ∀ i, At (f (v i)) (g i)) : At (sumBox n p f) (∑ i, g i) := by
  have hl := sum_le_sum (s := univ) (fun i _ => (h i).1)
  have hu := sum_le_sum (s := univ) (fun i _ => (h i).2)
  rw [hs.total (fun e => (f e).real.lo)] at hl
  rw [hs.total (fun e => (f e).real.hi)] at hu
  simpa [At,TestData.Enclosure.Contains,Box.real,sumBox,Function.comp_def] using And.intro hl hu

variable {b : BaseQ} {F : Base} {c : ℝ}

def Seed (b : BaseQ) (F : Base) (a c : ℝ) (n d : ℕ) : Prop :=
  ∀ m, m ≤ n → n ≤ m+d → (n+d)%2 = m%2 → ∀ j, At (b m j) (c * F (1-a) a m j)

lemma down_sum (hi : v i ≠ 0) : (∑ l, Moments.down v i l) + 1 = ∑ l, v l := by
  rw [← sum_erase_add _ (Moments.down v i) (mem_univ i),← sum_erase_add _ v (mem_univ i),add_assoc]
  rw [show Moments.down v i i+1 = v i by simp [Moments.down,Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]]
  exact congrArg (· + v i) (sum_congr rfl (fun l hl => by simp [Moments.down,(mem_erase.mp hl).1]))

/-- The regular recurrence consumes one unit of degree for a boundary term
and two for an interior term. Only masses of the initial parity occur. -/
lemma run_sound (ha : 0 ≤ (a:ℝ)) (ha' : (a:ℝ) < 1) (d : ℕ) {v : Fin n → ℕ}
    (hs : Shape v p) (hd : ∑ i, v i ≤ d) (hb : Seed b F a c n (∑ i, v i)) (j : Bool) :
    At (run b a d n j p) (c*iterate F (1-a) a d n j v) := by
  induction d generalizing n p j with
  | zero => exact hb n le_rfl (by omega) (by omega) j
  | succ d ih =>
    cases n with
    | zero => exact hb 0 le_rfl (by omega) (by simp) j
    | succ n =>
      rw [iterate,step,run]
      by_cases h : ∃ i, v i ≠ 0
      · let i := pivot v h
        let q := Moments.down v i
        have hi : v i ≠ 0 := pivot_ne _ _
        have hq : Shape q (lower p (v i)) := hs.down hi
        have hp : p ≠ [] := by have := hs.mem hi; intro e; rw [e] at this; contradiction
        simp only [dite_eq_left h,ite_eq_right hp]
        apply at_join (List.mem_dedup.mpr (hs.mem hi))
        have hdeg : (∑ l, q l)+1 = ∑ l, v l := down_sum hi
        let T := iterate F (1-a) a d
        let f := sourceQ (run b a d) n j (lower p (v i))
        have src (l : Fin (n+1)) : At (f (q l)) (c * sourceOf T j q l) := by
          unfold f sourceQ sourceOf
          split
          · next hl =>
            have hz : ∑ t, omitAt q l t = ∑ t, q t := by
              rw [Fin.sum_univ_succAbove q l,hl,zero_add]; rfl
            have h₁ (j') := ih (hq.omit hl) (by omega)
              (by intro m hm h' he; exact hb m (by omega) (by omega) (by omega)) j'
            rw [mul_sub]
            apply (h₁ j).sub
            split
            · exact h₁ false
            · rw [mul_zero]; exact at_zero
          · next hl =>
            have hz := down_sum hl
            have hh := ih (hq.down hl) (by omega)
              (by intro m hm h' he; exact hb m (by omega) (by omega) (by omega)) j
            rw [mul_left_comm]
            simpa only [Rat.cast_natCast] using hh.scale (a := q l) (by positivity)
        have h₁ := src i
        rw [show q i = v i-1 by simp [q,Moments.down]] at h₁
        have h₂ := at_sum hq src
        have h₃ := h₁.sub (h₂.scale (a := a/(1+n*a)) (by push_cast; positivity))
        have h₄ := h₃.scale (a := 1/(1-a)) (by push_cast; exact div_nonneg zero_le_one (sub_nonneg.mpr ha'.le))
        convert h₄ using 1
        push_cast
        rw [← mul_sum,show 1-(a:ℝ)+(n+1:ℝ)*a = 1+n*(a:ℝ) by ring]
        dsimp only [i,T,q]
        ring
      · simp only [dite_eq_right h,hs.empty h,ite_true]
        push Not at h
        exact hb _ le_rfl (by omega) (by simp [h]) j

end
end SphericalCovering.ChartMiddle.Regular
