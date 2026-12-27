module

public import GapGroup

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {K : Type*} [Field K] {I D U : Type} [DecidableEq D] [Fintype U] [DecidableEq U]
  (a : D → I → Tri U) {T : Finset D} {t : ℕ} {w : Finset D → K}

def misses (L : Finset D) (i j : I) := L.filter (fun x => a x i ≠ a x j)

def totalHits (L : Finset D) (i j : I) := ∑ x ∈ L, hits (a x) i j

omit [DecidableEq D] in
private theorem cost_pair (x y : D) (hn : Fintype.card (Tri U) = 729) :
    Rect (fun i j => hits (a x) i j + hits (a y) i j = 1)
      (swap (K := K) (a x) (a y)) (729^2) := by
  let u (i : I) := (a x i,a y i)
  let v (r : Tri U × Tri U) (j : I) := if (r.1 = a x j ↔ r.2 = a y j) then (0:K) else 1
  refine ((Rect.rows u v ?_).mono ?_).cong ?_
  · intro i j h
    by_cases hx : a x i = a x j <;> by_cases hy : a y i = a y j <;>
      simp [u,v,hx,hy,hits] at h ⊢
  · norm_num [hn]
  · intro i j; unfold v u swap paired; congr 1

omit [DecidableEq U] in
private theorem extend_eval (hz : (2:K) = 0) (h : Exchange T t w)
    {x y : D} (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) (i j : I) :
    (put x w - put y w) (misses a (insert x (insert y T)) i j) =
      swap (a x) (a y) i j * w (misses a T i j) := by
  let S := misses a T i j
  have sx : x ∉ S := notMem_mono (filter_subset _ _) hx
  have sy : y ∉ S := notMem_mono (filter_subset _ _) hy
  have zx : w (insert x S) = 0 := by by_contra nz; exact hx ((h.layer _ nz).1 (mem_insert_self ..))
  have zy : w (insert y S) = 0 := by by_contra nz; exact hy ((h.layer _ nz).1 (mem_insert_self ..))
  have neg (r : K) : -r = r := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul,hz,zero_mul]
  unfold S misses at sx sy zx zy
  by_cases ax : a x i = a x j <;> by_cases ay : a y i = a y j <;>
    simp [misses,filter_insert,swap,paired,put,ax,ay,sx,sy,ne,Ne.symm ne,
      erase_insert_of_ne ne,zx,zy,neg]

omit [Fintype U] [DecidableEq U] in
private theorem hits_pair {x y : D} (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) (i j : I) :
    totalHits a (insert x (insert y T)) i j =
    hits (a x) i j + hits (a y) i j + totalHits a T i j := by
  unfold totalHits; rw [sum_insert (by simp [hx,ne]),sum_insert hy,add_assoc]

private def price (t : ℕ) : ℝ := (841*729^4)^(t/3)*(729^2)^(t%3)

private theorem next_cost {x y : D} (hz : (2:K) = 0) (hn : Fintype.card (Tri U) = 729)
    (h : Exchange T t w) (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (rem : t%3 < 2)
    (prev : Rect (fun i j => totalHits a T i j = t) (fun i j => w (misses a T i j)) (price t)) :
    Rect (fun i j => totalHits a (insert x (insert y T)) i j = ↑(t+1 : ℕ))
      (fun i j => (put x w - put y w) (misses a (insert x (insert y T)) i j)) (price (t+1)) := by
  have p : price (t+1) = 729^2 * price t := by
    unfold price; rw [show (t+1)/3 = t/3 by omega,show (t+1)%3 = t%3+1 by omega,pow_succ]; ring
  rw [p]
  refine ((cost_pair (K := K) a x y hn).mul prev ?_).cong (fun i j => (extend_eval a hz h hx hy ne i j).symm)
  intro i j he ht
  rw [hits_pair a hx hy ne,he,ht,Nat.cast_add,Nat.cast_one,add_comm]

private theorem generators_cost (ψ : AddChar (ZMod 3) K) (hp : ψ.IsPrimitive) (hz : (2:K) = 0)
    (hn : Fintype.card (Tri U) = 729) (h : Exchange T t w) :
    Rect (fun i j => totalHits a T i j = t) (fun i j => w (misses a T i j)) (price t) := by
  induction t using Nat.strongRecOn generalizing T w with
  | ind t ih =>
    cases h with
    | empty =>
      simpa [price,totalHits,misses] using Rect.one (P := fun _ _ : I => (0:ZMod 3) = 0)
        (fun _ => (1:K)) (fun _ => 1) (by simp)
    | @pair x y S n g hs hx hy ne =>
      by_cases rem : n%3 < 2
      · exact next_cost a hz hn hs hx hy ne rem (ih n (by omega) hs)
      cases hs with
      | empty => omega
      | @pair r s R l f hr rx sy rs =>
        cases hr with
        | empty => omega
        | @pair u v T t w h hu hv uv =>
          have h₁ := h.pair hu hv uv
          have h₂ := h₁.pair rx sy rs
          have hc : (Fintype.card (Tri U) : K) = 1 := by
            rw [hn,show (729:ℕ) = 364*2+1 by decide]
            simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,hz,mul_zero,zero_add]
          have gr := group_cost ψ hp hz hc (a x) (a y) (a r) (a s) (a u) (a v)
          rw [hn,Nat.cast_ofNat] at gr
          have eq : price (t+1+1+1) = 841*729^4 * price t := by
            unfold price
            rw [show (t+1+1+1)/3 = t/3+1 by omega,show (t+1+1+1)%3 = t%3 by omega,pow_succ]; ring
          rw [eq]
          refine (gr.mul (ih _ (by omega) h) ?_).cong ?_
          · intro i j he ht
            rw [hits_pair a hx hy ne,hits_pair a rx sy rs,hits_pair a hu hv uv,ht,
              ← add_assoc,← add_assoc,he,zero_add]
            rw [show t+1+1+1 = t+3 by omega,Nat.cast_add,show ((3:ℕ):ZMod 3) = 0 by decide,add_zero]
          · intro i j
            rw [extend_eval a hz h₂ hx hy ne,extend_eval a hz h₁ rx sy rs,extend_eval a hz h hu hv uv]
            ring

private theorem price_bound (t : ℕ) :
    price t ≤ 6561 * (729:ℝ)^(2*t) * (19/162:ℝ)^t := by
  let c : ℝ := 729^2 * (19/162)
  have eq : (729:ℝ)^(2*t) * (19/162:ℝ)^t = c^t := by rw [pow_mul,← mul_pow]
  rw [mul_assoc,eq,show c^t = c^(3*(t/3)+t%3) by congr 1; omega,pow_add,pow_mul]
  unfold price
  have h : (729:ℝ)^(2*(t%3)) ≤ 6561 * c^(t%3) := by
    have le : t%3 ≤ 2 := by omega
    generalize t%3 = v at *
    interval_cases v <;> norm_num [c]
  rw [pow_mul] at h
  rw [← mul_assoc, mul_comm 6561,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num [c]) _) h
    (by positivity) (by unfold c; positivity)

omit [DecidableEq D] [DecidableEq U] in
theorem total_hits (L : Finset D) (i j : I) :
    totalHits a L i j = ((L.card : ZMod 3) - (misses a L i j).card) := by
  have e : (L.filter fun x => a x i = a x j).card + (misses a L i j).card = L.card :=
    card_filter_add_card_filter_not _
  apply eq_sub_iff_add_eq.mpr
  unfold totalHits hits
  have he : (∑ x ∈ L, if a x i = a x j then (1:ZMod 3) else 0) =
      ((L.filter fun x => a x i = a x j).card : ZMod 3) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine Eq.trans ?_ ((congrArg (· + ((misses a L i j).card:ZMod 3)) he).trans (by rw [← Nat.cast_add,e]))
  congr 1
  apply sum_congr rfl; intro x _
  by_cases h : a x i = a x j <;> simp [h]

private theorem extend_cost (ψ : AddChar (ZMod 3) K) (hp : ψ.IsPrimitive) (hz : (2:K) = 0)
    (hn : Fintype.card (Tri U) = 729) (h : Exchange T t w) (L : Finset D) (sub : T ⊆ L) :
    Rect (fun i j => totalHits a L i j = L.card - (t:ZMod 3))
      (fun i j => w (misses a L i j)) (6561*729^L.card*(19/162:ℝ)^t) := by
  let r (i : I) (x : ↥(L \ T)) := a x i
  have eq (i j : I) : r i = r j ↔ misses a L i j ⊆ T := by
    simp only [funext_iff,r,Subtype.forall,mem_sdiff,misses,subset_iff,mem_filter]; grind
  have mm (i j : I) (he : r i = r j) : misses a L i j = misses a T i j := by
    have h' := (eq i j).mp he
    unfold misses at *
    exact Subset.antisymm (fun x hx => mem_filter.mpr ⟨h' hx,(mem_filter.mp hx).2⟩)
      (filter_subset_filter _ sub)
  have rem := Rect.rows r (fun u j => bit (K := K) u (r j)) (P := fun i j => r i = r j)
    (by intro i j ne; by_contra hne; simp [bit,hne] at ne)
  refine (((generators_cost a ψ hp hz hn h).mul rem ?_).mono ?_).cong ?_
  · intro i j ht he
    rw [total_hits,mm i j he]
    rw [total_hits,h.size,Nat.cast_mul,Nat.cast_ofNat,two_mul] at ht
    have m : ((misses a T i j).card : ZMod 3) = t := by
      rw [sub_eq_iff_eq_add] at ht
      exact (add_left_cancel ht).symm
    rw [m]
  · rw [Fintype.card_fun,Fintype.card_coe,hn,Nat.cast_pow,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right (price_bound t) (by positivity)).trans ?_
    rw [mul_right_comm _ ((19/162:ℝ)^t),mul_assoc 6561,← pow_add,← h.size,
      card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
  · intro i j
    by_cases he : r i = r j
    · rw [mm i j he]; simp [bit,he]
    have z : w (misses a L i j) = 0 := by by_contra nz; exact he ((eq i j).mpr (h.layer _ nz).1)
    simp [bit,he,z]

variable [Fintype D]

theorem layer_cost (ψ : AddChar (ZMod 3) K) (hp : ψ.IsPrimitive) (hz : (2:K) = 0)
    (hn : Fintype.card (Tri U) = 729) (L : Finset D) (v : Vanish t w) (h : Layer L t w) :
    Rect (fun i j => totalHits a L i j = L.card - (t:ZMod 3))
      (fun i j => w (misses a L i j))
      (L.card.choose t * (6561*729^L.card*(19/162:ℝ)^t)) := by
  let S := L.powersetCard t
  let R (f : Finset D → K) (s : ↥S) := f s
  let V := ↥S → K
  let ev : V →ₗ[K] (I → I → K) :=
    { toFun := fun f i j => if h : misses a L i j ∈ S then f ⟨_,h⟩ else 0
      map_add' := by intro f g; ext i j; by_cases he : misses a L i j ∈ S <;> simp [he,V]
      map_smul' := by intro c f; ext i j; by_cases he : misses a L i j ∈ S <;> simp [he,V] }
  have eval (f : Finset D → K) (hf : Layer L t f) (i j : I) :
      ev (R f) i j = f (misses a L i j) := by
    change (if h : misses a L i j ∈ S then R f ⟨_,h⟩ else 0) = _
    split_ifs with he
    · rfl
    · exact (by by_contra nz; exact he (mem_powersetCard.mpr (hf _ nz)) : f (misses a L i j) = 0).symm
  have mem : R w ∈ Submodule.span K (R '' generators K L t) := by
    have hs := exchange_span h v
    clear h v
    induction hs using Submodule.span_induction with
    | mem f hf => exact Submodule.subset_span ⟨f,hf,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ c hu
  have dim : Module.finrank K V = L.card.choose t := by
    unfold V S
    rw [Module.finrank_pi,Fintype.card_coe,card_powersetCard]
  rw [← dim]
  refine (Rect.span ev mem ?_ (by positivity)).cong (eval w h)
  rintro _ ⟨f,⟨T,hT,hf⟩,rfl⟩
  exact (extend_cost a ψ hp hz hn hf L hT).cong (fun i j =>
    (eval f (fun s hs => ⟨(hf.layer _ hs).1.trans hT,(hf.layer _ hs).2⟩) i j).symm)

end PureWords.Gap
end
