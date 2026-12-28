module

public import GridAdmissible
public import Descent
public import OrderGrowth

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest.WidthStep
open Classical Finset Module

variable {m n t k q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin m)) (Fin n) K t} {e : Positions m n ≃ J}
  {f : Table (Fin m) (Fin n) K} {I : Finset (Fin m)} {W : ℕ → ℕ}

/-- Width slots are zero based: `W 0, W 1, W 2, …` stand for `q, q, B₃, …`. -/
def volume (W : ℕ → ℕ) (k : ℕ) := ∏ i ∈ range k, W i

def Fits (W : ℕ → ℕ) (x : Positions m n) : Prop :=
  ∀ i : Fin m, i.val + 1 ≤ #{a | positionIndex a (x a) ≤ W i.val}

def AdmitsPoint (q : ℕ) (W : ℕ → ℕ) (x : Positions m n) : Prop := ShortPair q x ∧ Fits W x

private theorem rows (d : Fin m → ℕ) (S : Finset (Fin m))
    (low : ∀ x, f x ≠ 0 → ∀ a ∈ S, (x a).val < d a) :
    (fullCut f S).rank ≤ ∏ a ∈ S, d a := by
  induction S using Finset.induction_on with
  | empty => simpa using fullCut_empty f
  | @insert a S ha ih =>
    let D := univ.filter fun i : Fin n => i.val < d a
    have card : D.card ≤ (range (d a)).card := card_le_card_of_injOn Fin.val
      (fun _ h => mem_range.mpr (mem_filter.mp h).2) (fun _ _ _ _ => Fin.ext)
    rw [prod_insert ha,mul_comm]
    refine (fullCut_insert (f:=f) ha D (fun x hx => mem_filter.mpr
      ⟨mem_univ _,low x hx a (mem_insert_self ..)⟩)).trans (Nat.mul_le_mul
        (ih fun x hx b hb => low x hx b (mem_insert_of_mem hb)) ?_)
    simpa using card

/-- Sort only the live coordinates. Each entry is assigned to exactly one
permutation, even in ties. The two relative cuts give a product bound. -/
theorem permuted_rank (card : I.card = k) (onI : On I f)
    (fit : ∀ x, f x ≠ 0 → ∀ i : Fin k,
      i.val + 1 ≤ #(I.filter fun a => positionIndex a (x a) ≤ W i.val))
    (S : Finset (Fin m)) (sub : S ⊆ I) :
    (fullCut f S).rank ≤ k.factorial * Nat.sqrt (volume W k) := by
  let E : ↥I ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using card)
  let v (x : Positions m n) (i : Fin k) := (x (E.symm i).val).val + 1
  let tag (x : Positions m n) := Tuple.sort (v x)
  let g (σ : Equiv.Perm (Fin k)) : Table (Fin m) (Fin n) K :=
    fun x => if tag x = σ then f x else 0
  have sum : fullCut f S = ∑ σ, fullCut (g σ) S := by
    ext x y
    simp [Matrix.sum_apply,fullCut,g]
  rw [sum]
  refine sum_rank_bound univ _ (by simp [Fintype.card_perm]) ?_
  intro σ _
  have dep : On I (g σ) := by
    intro x y h
    have eq : v x = v y := funext fun i => by simp [v,h _ (E.symm i).property]
    simp only [g,tag,eq,onI x y h]
  let d (a : Fin m) := if h : a ∈ I then W (σ.symm (E ⟨a,h⟩)).val else 0
  have low (x) (hx : g σ x ≠ 0) (a) (ha : a ∈ I) : (x a).val < d a := by
    have eq : tag x = σ := by by_contra h; exact hx (ite_eq_right h)
    have ne : f x ≠ 0 := by simpa [g,eq] using hx
    let i := σ.symm (E ⟨a,ha⟩)
    have count : i.val + 1 ≤ #{b | v x b ≤ W i.val} := by
      refine (fit x ne i).trans ?_
      let u (b : Fin m) := if h : b ∈ I then E ⟨b,h⟩ else i
      apply card_le_card_of_injOn u
      · intro b hb
        obtain ⟨hb,h⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_univ _,by simpa [u,v,hb,positionIndex] using h⟩
      · intro b hb c hc h
        simp only [u,dite_eq_left (mem_filter.mp hb).1,dite_eq_left (mem_filter.mp hc).1] at h
        exact congrArg Subtype.val (E.injective h)
    have h : v x (tag x i) ≤ W i.val := (order_count_iff (v x) i _).mp count
    rw [eq] at h
    simpa [v,i,d,ha,Nat.succ_le_iff] using h
  have prod : (∏ a ∈ I, d a) = volume W k := by
    rw [← prod_coe_sort I d,volume,Finset.prod_range W]
    simpa [d] using (E.trans σ.symm).prod_comp (fun i : Fin k => W i.val)
  rw [Nat.le_sqrt,← prod,← prod_sdiff sub]
  apply Nat.mul_le_mul _ (rows d S fun x hx a ha => low x hx a (sub ha))
  rw [← relative_cut dep]
  exact rows d _ fun x hx a ha => low x hx a (mem_sdiff.mp ha).1

/-- Interpolate an arbitrary subset of the low cube, including the case
where the varying axes are a strict subset of the ambient grid. -/
private theorem low_count {Y : Type} [Fintype Y] (hq : 0 < q) (hn : q ≤ n)
    (fixed : ∀ j, (G.D j).card + 2 ≤ m) (emb : Y → Positions m n)
    (inj : Function.Injective emb) (full : ∀ y, emb y ∈ pivots G e)
    (low : ∀ y a, (emb y a).val < q) : Fintype.card Y ≤ t*q^(m-2) := by
  let D := Σ j : Fin t, (↥(G.D j) → Fin q)
  let code (y : Y) (a : Fin m) : Fin q := ⟨_,low y a⟩
  let L : (D → K) →ₗ[K] (Y → K) :=
    { toFun := fun c y => ∑ j, G.g j (emb y) * c ⟨j,fun a => code y a.val⟩
      map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum,mul_left_comm] }
  have onto : Function.Surjective L := by
    intro w
    let z := Function.extend emb w (fun _ => 0)
    obtain ⟨g,hg⟩ := pivotRestriction_surjective (reading e) G.space (fun j => z (e.symm j.val))
    obtain ⟨u,hu,repr⟩ := (G.mem _).mp g.property
    let c := fun p : D => u p.1 (fun a => Fin.castLE hn
      (if h : a ∈ G.D p.1 then p.2 ⟨a,h⟩ else ⟨0,hq⟩))
    refine ⟨c,?_⟩
    funext y
    have hit := congrFun hg ⟨e (emb y),full y⟩
    change g.val (e.symm (e (emb y))) = z (e.symm (e (emb y))) at hit
    rw [Equiv.symm_apply_apply] at hit
    refine Eq.trans ?_ (hit.trans (inj.extend_apply w (fun _ => 0) y))
    rw [repr,Finset.sum_apply (M := fun _ => K) (emb y) univ (fun j => G.g j * u j)]
    change (∑ j, G.g j (emb y) * c ⟨j,fun a => code y a.val⟩) =
      ∑ j, G.g j (emb y) * u j (emb y)
    refine sum_congr rfl fun j _ => congrArg (G.g j (emb y) * ·) ?_
    apply hu j
    intro a ha
    simp only [dite_eq_left ha,code,Fin.castLE_mk,Fin.eta]
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_pi,D,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe] at dim
  exact dim.trans ((sum_le_sum (g := fun _ => q ^ (m-2)) fun j _ =>
    Nat.pow_le_pow_right hq (Nat.le_sub_of_add_le (fixed j))).trans (by simp))

/-- Project onto a pair when all other axes are high. Every such pair
supplies a disjoint `(m-2)`-cube of pivots. -/
private theorem pair_columns (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (down : Down positionIndex (pivots G e)) (A : Finset (Fin m)) (two : A.card = 2)
    (D : Finset (↥A → Fin n)) (reps : ∀ p : ↥D, ∃ x ∈ pivots G e,
      (∀ a ∉ A, q ≤ (x a).val) ∧ ∀ a : ↥A, x a = p.val a) (hn : q ≤ n) : D.card ≤ t := by
  choose x hx high read using reps
  let Y := ↥D × (↥(Aᶜ) → Fin q)
  let emb (y : Y) : Positions m n := fun a => if h : a ∈ A then x y.1 a
    else Fin.castLE hn (y.2 ⟨a,mem_compl.mpr h⟩)
  have inj : Function.Injective emb := by
    intro y z eq
    apply Prod.ext
    · apply Subtype.ext
      funext a
      rw [← read,← read]
      simpa [emb,a.property] using congrFun eq a.val
    · funext a
      apply Fin.castLE_injective hn
      simpa [emb,mem_compl.mp a.property] using congrFun eq a.val
  have full (y : Y) : emb y ∈ pivots G e := by
    apply down _ (hx y.1)
    intro a
    by_cases ha : a ∈ A
    · simp [emb,ha]
    rw [show emb y a = Fin.castLE hn (y.2 ⟨a,mem_compl.mpr ha⟩) from dite_eq_right ha]
    exact Nat.succ_le_succ ((y.2 ⟨a,mem_compl.mpr ha⟩).isLt.le.trans (high _ a ha))
  have low (y : Y) (a : Fin m) : (emb y a).val < q := by
    by_cases ha : a ∈ A
    · obtain ⟨i,j,ne,prod⟩ := short_pivot (by have := card_le_univ A; simp [two] at this; omega)
        size fixed down (hx y.1)
      have hi : (x y.1 i).val < q := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans prod
      have hj : (x y.1 j).val < q := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans prod
      have sub : ({i,j} : Finset (Fin m)) ⊆ A := insert_subset
        (by by_contra h; exact hi.not_ge (high _ _ h))
        (singleton_subset_iff.mpr (by by_contra h; exact hj.not_ge (high _ _ h)))
      have eq := eq_of_subset_of_card_le sub (by simp [two,ne])
      rw [show emb y a = x y.1 a from dite_eq_left ha]
      rw [← eq,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    rw [show emb y a = Fin.castLE hn (y.2 ⟨a,mem_compl.mpr ha⟩) from dite_eq_right ha]
    exact (y.2 ⟨a,mem_compl.mpr ha⟩).isLt
  have count := low_count hq hn fixed emb inj full low
  simp only [Y,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    card_compl,two] at count
  exact Nat.le_of_mul_le_mul_right count (pow_pos hq _)

private theorem small_price {r : ℕ} (hr : 0 < r) (onI : On I f) (small : I.card ≤ 3)
    (one : ∀ a ∈ I, (fullCut f {a}).rank ≤ 2*r) (S : Finset (Fin m)) (sub : S ⊆ I) :
    (fullCut f S).rank ≤ 2*r := by
  have bound (T : Finset (Fin m)) (ht : T ⊆ I) (h : T.card ≤ 1) : (fullCut f T).rank ≤ 2*r := by
    rcases h.eq_or_lt with h | h
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h
      exact one a (ht (mem_singleton_self _))
    rw [card_eq_zero.mp (by omega : T.card = 0)]
    exact (fullCut_empty _).trans (by omega)
  by_cases h : S.card ≤ 1
  · exact bound S sub h
  rw [← relative_cut onI]
  exact bound _ sdiff_subset (by rw [card_sdiff_of_subset sub]; omega)

private theorem start_price (hm : 2 ≤ m) (hq : 0 < q) (size : t ≤ q)
    (fixed : ∀ j, (G.D j).card + 2 ≤ m) (down : Down positionIndex (pivots G e))
    (x : Positions m n) (clean : Clean (pivots G e) f I x) (out : ∃ a, a ∉ I)
    (high : ∀ a ∉ I, q ≤ (x a).val) (card : I.card = k) (hk : k = 2 ∨ k = 3) :
    ∀ S ⊆ I, (fullCut (fibre I x f) S).rank ≤ 2*(if k = 2 then Nat.sqrt q else q) := by
  obtain ⟨d,hd⟩ := out
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl]
    refine small_price (Nat.sqrt_pos.mpr hq) (fibre_on _ _ _) (by omega) ?_
    intro a ha
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (I \ {a}).card = 1 by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha),card,card_singleton])
    refine strip_rank (range (Nat.sqrt q)) (card_range _).le (fibre_on _ _ _) a ha
      (fun y => (y b).val) (by simp [hb,← Fin.ext_iff]) ?_
    intro y hy far
    obtain ⟨z,hz,eq,off⟩ := fibre_pivot clean hy
    obtain ⟨c,hc⟩ := root_axis (q:=q) hm
      (fun _ v i hi le => ⟨⟨i-1,by unfold positionIndex at le; omega⟩,Nat.sub_add_cancel hi⟩)
      size fixed down hz
    change (z c).val + 1 ≤ Nat.sqrt q at hc
    have inside : c ∈ I := by
      by_contra bad
      rw [off c bad] at hc
      exact (high c bad).not_gt (hc.trans
        ((Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq)).trans (Nat.sqrt_le q)))
    rw [eq c inside] at hc
    have ne : c ≠ a := by rintro rfl; omega
    have cb : c = b := mem_singleton.mp (hb ▸ (mem_sdiff.mpr ⟨inside,by simpa using ne⟩ : c ∈ I \ {a}))
    exact mem_range.mpr (cb ▸ hc)
  · rw [ite_eq_right (by decide : (3:ℕ) ≠ 2)]
    refine small_price hq (fibre_on _ _ _) card.le ?_
    intro a ha
    let A := I \ {a}
    let code (y : Positions m n) (b : ↥A) := y b.val
    let D := (univ.filter fun z => z ∈ pivots G e ∧ ∀ b ∉ A, q ≤ (z b).val).image code
    have two : A.card = 2 := by
      rw [show A = I \ {a} from rfl,card_sdiff_of_subset (singleton_subset_iff.mpr ha),card,card_singleton]
    have count : D.card ≤ t := by
      refine pair_columns hq size fixed down A two D ?_ ((high d hd).trans (x d).isLt.le)
      intro p
      obtain ⟨z,hz,eq⟩ := mem_image.mp p.property
      exact ⟨z,(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2,congrFun eq⟩
    refine strip_rank D (count.trans size) (fibre_on _ _ _) a ha code
      (fun y z => ⟨fun h b hb => congrFun h ⟨b,hb⟩,fun h => funext fun b => h _ b.property⟩) ?_
    intro y hy far
    obtain ⟨z,hz,eq,off⟩ := fibre_pivot clean hy
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz,?_⟩,funext fun b => eq _ (mem_sdiff.mp b.property).1⟩
    intro b hb
    by_cases h : b ∈ I
    · have ba : b = a := by by_contra ne; exact hb (mem_sdiff.mpr ⟨h,by simpa using ne⟩)
      rwa [ba,eq a ha]
    rw [off b h]; exact high b h

/-- Sufficient prices; the first two steps can use the sharper strip estimates. -/
def price (q : ℕ) (W : ℕ → ℕ) (k : ℕ) :=
  if k = 2 ∨ k = 3 then 2*(if k = 2 then Nat.sqrt q else q)
  else k.factorial * Nat.sqrt (volume W k)

structure Schedule (q : ℕ) (W : ℕ → ℕ) : Prop where
  first : W 0 = q
  second : W 1 = q
  mono : Monotone W
  budget : ∀ k, 2 ≤ k → q * price q W k ≤ W k

/-- Every support entry has the preceding widths before the next fibre
is priced. The exceptional point is excluded by its own count at slot `k`. -/
theorem support (hm : 2 ≤ m) (hq : 0 < q) (sched : Schedule q W) (size : t ≤ q)
    (fixed : ∀ j, (G.D j).card + 2 ≤ m) (down : Down positionIndex (pivots G e))
    (kill : KillsProper G f) (single : {w | f w ≠ 0 ∧ w ∉ pivots G e}.Subsingleton)
    (exception : ∀ x, f x ≠ 0 → x ∉ pivots G e → AdmitsPoint q W x) :
    (∀ x, f x ≠ 0 → AdmitsPoint q W x) ∧
      ∀ S, (fullCut f S).rank ≤ m.factorial * Nat.sqrt (volume W m) := by
  have pair (x) (hx : f x ≠ 0) : ShortPair q x := by
    by_cases h : x ∈ pivots G e
    · exact short_pivot hm size fixed down h
    exact (exception x hx h).1
  have step (k : ℕ) (hk : k < m) (x) (hx : f x ≠ 0) :
      k+1 ≤ #{a | positionIndex a (x a) ≤ W k} := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      have low : q ≤ W k := sched.first ▸ sched.mono (Nat.zero_le k)
      by_cases base : k < 2
      · obtain ⟨a,b,ne,prod⟩ := pair x hx
        have ha : positionIndex a (x a) ≤ W k :=
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (prod.trans low)
        have hb : positionIndex b (x b) ≤ W k :=
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (prod.trans low)
        exact (show k+1 ≤ 2 by omega).trans (one_lt_card.mpr
          ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,b,mem_filter.mpr ⟨mem_univ _,hb⟩,ne⟩)
      by_contra! bad
      obtain ⟨A,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ _)
        (Nat.le_of_lt_succ bad) (by simpa using hk.le : k ≤ (univ : Finset (Fin m)).card)
      have out : ∃ a, a ∉ A := by
        by_contra! all
        have eq := eq_univ_of_forall all
        rw [eq,card_univ,Fintype.card_fin] at card; omega
      have high (a) (ha : a ∉ A) : W k < positionIndex a (x a) := by
        by_contra! h; exact ha (sub (mem_filter.mpr ⟨mem_univ _,h⟩))
      have inside (y : Positions m n) (same : ∀ a ∉ A, y a = x a) (j : ℕ) (hj : j ≤ k) :
          (univ.filter fun a => positionIndex a (y a) ≤ W j) ⊆ A := by
        intro a h
        by_contra miss
        have le := (mem_filter.mp h).2
        rw [same a miss] at le
        exact (high a miss).not_ge (le.trans (sched.mono hj))
      have clean : Clean (pivots G e) f A x := by
        intro y hy same
        by_contra miss
        have h := (exception y hy miss).2 ⟨k,hk⟩
        exact (Nat.not_succ_le_self k) (h.trans ((card_le_card (inside y same k le_rfl)).trans card.le))
      refine (sched.budget k (by omega)).not_gt (fibre_price (hq.trans_le low) size kill down single
        out x hx clean high ?_)
      unfold price
      split
      · exact start_price hm hq size fixed down x clean out
          (fun a ha => low.trans (Nat.le_of_lt_succ (high a ha))) card (by assumption)
      · refine permuted_rank card (fibre_on _ _ _) ?_
        intro y hy i
        let z := fill A x y
        have same (a) (ha : a ∉ A) : z a = x a := ite_eq_right ha
        refine (ih i.val i.isLt (i.isLt.trans hk) z hy).trans (card_le_card ?_)
        intro a ha
        have mem := inside z same i.val i.isLt.le ha
        exact mem_filter.mpr ⟨mem,by simpa [z,fill,mem] using (mem_filter.mp ha).2⟩
  have pack : Packed (fun i : Fin m => W i.val) positionIndex f := fun x hx i => step _ i.isLt x hx
  exact ⟨fun x hx => ⟨pair x hx,pack x hx⟩,fun S => permuted_rank (by simp) (on_univ f) pack S (subset_univ _)⟩

theorem normal (hm : 2 ≤ m) (sched : Schedule q W) (size : t < q)
    (fixed : ∀ j, (G.D j).card + 2 ≤ m) (down : Down positionIndex (pivots G e))
    {z} (miss : z ∉ pivots G e) (adm : AdmitsPoint q W z) :
    ∃ f : Table (Fin m) (Fin n) K, f z = 1 ∧ (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧
      (∀ x, f x ≠ 0 → AdmitsPoint q W x ∧ (x = z ∨ x ∈ pivots G e ∧ e x < e z)) ∧
      ∀ S, (fullCut f S).rank ≤ m.factorial * Nat.sqrt (volume W m) := by
  obtain ⟨f,⟨one,zero,supp⟩,_⟩ := normal_at miss
  have only (x) (hx : f x ≠ 0) (bad : x ∉ pivots G e) : x = z :=
    (supp x hx).resolve_right fun h => bad h.1
  obtain ⟨fit,ranks⟩ := support hm (by omega) sched size.le fixed down (f:=f)
    (fun j _ u hu => zero _ (G.term j u hu))
    (fun x hx y hy => (only x hx.1 hx.2).trans (only y hy.1 hy.2).symm)
    (fun x hx bad => (only x hx bad).symm ▸ adm)
  exact ⟨f,one,zero,fun x hx => ⟨fit x hx,supp x hx⟩,ranks⟩

theorem fresh (hm : 2 ≤ m) (sched : Schedule q W) (size : t < q)
    (fixed : ∀ j, (G.D j).card + 2 ≤ m) (T : Table (Fin m) (Fin n) K) (fail : T ∉ G.space)
    (down : Down positionIndex (pivots (G.pencil T (on_univ T)) e)) :
    ∃ z, (∀ x, x ∈ pivots (G.pencil T (on_univ T)) e ∧ x ∉ pivots G e ↔ x = z) ∧
      AdmitsPoint q W z ∧ ∃ f : Table (Fin m) (Fin n) K,
        (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧ (∑ x, f x * T x) = 1 ∧
        (∀ x, f x ≠ 0 → AdmitsPoint q W x) ∧
        ∀ S, (fullCut f S).rank ≤ m.factorial * Nat.sqrt (volume W m) := by
  obtain ⟨z,new,f,kill,supp,zero,one,hz⟩ := fresh_separator G e T fail
  obtain ⟨fit,ranks⟩ := support hm (by omega) sched (Nat.succ_le_of_lt size) (pencil_fixed hm fixed T)
    down kill (fun _ h => (h.2 (supp _ h.1)).elim) (fun x hx bad => (bad (supp x hx)).elim)
  exact ⟨z,new,fit z hz,f,zero,one,fit,ranks⟩

/-- The least integer whose square dominates `s`. This rounds only
after multiplying the square root by the entire factorial price. -/
def ceilRoot (s : ℕ) := if s = 0 then 0 else Nat.sqrt (s-1) + 1

theorem ceilRoot_le (s b : ℕ) : ceilRoot s ≤ b ↔ s ≤ b*b := by
  unfold ceilRoot
  split
  · subst s; simp
  have h : b ≤ Nat.sqrt (s-1) ↔ b*b ≤ s-1 := Nat.le_sqrt
  omega

def next (q k b V : ℕ) := max b (ceilRoot ((q*k.factorial)^2 * V))

/-- State after slot `k`: last width and the volume of the first `k+1` slots. -/
def state (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (q,q)
  | k+1 =>
    let p := state q k
    let b := if k = 0 then q else if k = 1 then 2*q*Nat.sqrt q else
      if k = 2 then 2*q*q else next q (k+1) p.1 p.2
    (b,p.2*b)

def paper (q k : ℕ) := (state q k).1

private theorem state_vol (q k : ℕ) : (state q k).2 = volume (paper q) (k+1) := by
  induction k with
  | zero => simp [volume,paper,state]
  | succ k ih =>
    rw [volume,prod_range_succ,← volume,← ih]
    rfl

theorem paper_start (q : ℕ) : paper q 0 = q ∧ paper q 1 = q ∧
    paper q 2 = 2*q*Nat.sqrt q ∧ paper q 3 = 2*q*q := by
  simp [paper,state]

theorem paper_next (q k : ℕ) (hk : 4 ≤ k) :
    paper q k = next q k (paper q (k-1)) (volume (paper q) k) := by
  cases k with
  | zero => omega
  | succ i =>
    rw [← state_vol]
    simp [paper,state,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]

theorem paper_schedule (hq : 0 < q) : Schedule q (paper q) := by
  obtain ⟨a,b,c,d⟩ := paper_start q
  refine ⟨a,b,monotone_nat_of_le_succ ?_,?_⟩
  · intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 4 ≤ k+1 by omega) with rfl | rfl | rfl | h
    · rw [a,b]
    · rw [b,c]
      exact (show q ≤ 2*q by omega).trans (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq))
    · rw [c,d]
      exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq)).trans (Nat.sqrt_le q))
    rw [paper_next q _ h]
    exact le_max_left _ _
  · intro k hk
    rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | h
    · rw [c]; simp [price,mul_left_comm,mul_assoc]
    · rw [d]; simp [price,mul_left_comm,mul_assoc]
    rw [paper_next q k h,price,ite_eq_right (by omega),← mul_assoc]
    refine le_trans ?_ (le_max_right _ _)
    let V := volume (paper q) k
    have sq : ((q*k.factorial) * Nat.sqrt V) * ((q*k.factorial) * Nat.sqrt V) ≤
        (q*k.factorial)^2 * V := by
      rw [mul_mul_mul_comm,← pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sqrt_le V)
    have le := sq.trans ((ceilRoot_le _ _).mp le_rfl)
    by_contra! lt
    exact le.not_gt (Nat.mul_lt_mul_of_lt_of_lt lt lt)

/-- Restoring up to `q` singleton readings on every axis costs at most
a factor `2^m` in each permuted box. -/
theorem restored_count (sched : Schedule q W) (m : ℕ) :
    m.factorial * (∏ i ∈ range m, (W i + q)) ≤ m.factorial * (2^m * volume W m) := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ i ∈ range m, 2 * W i := by
      apply prod_le_prod
      intro i _
      have h := sched.mono (Nat.zero_le i)
      rw [sched.first] at h
      omega
    _ = _ := by simp [prod_mul_distrib,volume]

private theorem round_bound (s : ℕ) : ceilRoot s ^ 2 ≤ 4*s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ceilRoot]
  have le : ceilRoot s ≤ 2 * Nat.sqrt s := by
    have a := Nat.sqrt_le_sqrt (Nat.sub_le s 1)
    have b := Nat.sqrt_pos.mpr hs
    rw [ceilRoot,ite_eq_right hs.ne']
    omega
  refine (Nat.pow_le_pow_left le 2).trans ?_
  rw [mul_pow,pow_two (Nat.sqrt s)]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le s)

private theorem paper_width_sq (hq : 0 < q) (k : ℕ) (hk : 4 ≤ k) :
    paper q k ^ 2 ≤ 4 * ((q*k.factorial)^2 * volume (paper q) k) := by
  have sched := paper_schedule hq
  have pos (i : ℕ) : 0 < paper q i := hq.trans_le (sched.first ▸ sched.mono (Nat.zero_le i))
  induction k, hk using Nat.le_induction with
  | base =>
    rw [paper_next q 4 le_rfl,next]
    apply max_choice (paper q (4-1)) (ceilRoot ((q*Nat.factorial 4)^2 * volume (paper q) 4)) |>.elim
    · intro h
      rw [h]
      obtain ⟨a,b,c,d⟩ := paper_start q
      have le : q*q ≤ volume (paper q) 4 := by
        simp only [volume,prod_range_succ,prod_range_zero,one_mul,a,b]
        exact (Nat.le_mul_of_pos_right _ (pos 2)).trans (Nat.le_mul_of_pos_right _ (pos 3))
      rw [show 4-1 = 3 by decide,d]
      refine le_trans ?_ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ le))
      have hfac : Nat.factorial 4 = 24 := by decide
      rw [hfac]
      ring_nf
      omega
    · intro h; rw [h]; exact round_bound _
  | succ k hk ih =>
    rw [paper_next q (k+1) (by omega),next]
    rcases max_choice (paper q (k+1-1)) (ceilRoot ((q*(k+1).factorial)^2 * volume (paper q) (k+1))) with h | h
    · rw [h,Nat.add_sub_cancel]
      refine ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ ?_) _) ?_))
      · rw [Nat.factorial_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      · rw [volume,volume,prod_range_succ]
        exact Nat.le_mul_of_pos_right _ (pos k)
    rw [h]; exact round_bound _

/-- Squaring clears the half power in the step `c ↦ 1 + 3c/2`.
Multiplying the volume by `q²` shifts the recurrence to a pure ratio. -/
theorem growth_step (hq : 0 < q) (k : ℕ) (hk : 4 ≤ k) :
    (q^2 * volume (paper q) (k+1))^2 ≤
      (4*k.factorial^2) * (q^2 * volume (paper q) k)^3 := by
  have eq : volume (paper q) (k+1) = volume (paper q) k * paper q k := prod_range_succ _ _
  rw [eq,← mul_assoc,mul_pow]
  refine (Nat.mul_le_mul_left _ (paper_width_sq hq k hk)).trans_eq ?_
  ring

/-- Uniform in `q`: at arity `j+4` the volume exponent is
`(15/2)(3/2)^j - 2`, starting at `11/2`. -/
theorem growth (j : ℕ) : ∃ C : ℕ, ∀ q : ℕ, 0 < q →
    (q^2 * volume (paper q) (j+4))^(2^(j+1)) ≤ C * q^(15*3^j) := by
  induction j with
  | zero =>
    refine ⟨16,fun q _ => ?_⟩
    obtain ⟨a,b,c,d⟩ := paper_start q
    change (q^2 * volume (paper q) 4)^2 ≤ 16 * q^15
    simp only [volume,prod_range_succ,prod_range_zero,one_mul,a,b,c,d]
    calc
      _ = 16 * q^14 * (Nat.sqrt q * Nat.sqrt q) := by ring
      _ ≤ 16 * q^14 * q := Nat.mul_le_mul_left _ (Nat.sqrt_le q)
      _ = _ := by ring
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨(4*(j+4).factorial^2)^(2^(j+1)) * C^3,fun q hq => ?_⟩
    let Z := q^2 * volume (paper q) (j+4)
    let d := 2^(j+1)
    rw [show j+1+4 = j+4+1 by omega,pow_succ' 2 (j+1),pow_mul]
    refine (Nat.pow_le_pow_left (growth_step hq (j+4) (by omega)) d).trans ?_
    rw [mul_pow,mul_assoc _ (C^3)]
    apply Nat.mul_le_mul_left
    change (Z^3)^d ≤ _
    rw [← pow_mul,mul_comm 3 d,pow_mul,pow_succ 3 j,← mul_assoc 15,pow_mul q,← mul_pow]
    exact Nat.pow_le_pow_left (hC q hq) 3

#check growth_step
#print axioms growth_step
#check growth
#print axioms growth

section Family
variable {A : Type} [Finite A]

/-- One subfield basis for the entire family, with the quotient and its
class chosen afterwards. No pivot or genericity hypothesis is needed. -/
theorem common {r : A → ℕ} (B : Subfield K) [Infinite B] (hm : 2 ≤ m) (hq : 0 < q)
    (sched : Schedule q W) (H : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j ≤ q) (fixed : ∀ j i, ((H j).D i).card + 2 ≤ m) :
    ∃ x : Parameters m n → K, (∀ a, x a ∈ B) ∧ Function.Injective (axisChange x) ∧
      ∀ j, ∀ U ≤ (H j).space, IncludesProper (H j) U →
        ∀ u ∈ (H j).space, u ∉ U → ∃ f : Table (Fin m) (Fin n) K,
          (∀ v ∈ U, (∑ z, f z * axisChange x v z) = 0) ∧
          (∑ z, f z * axisChange x u z) = 1 ∧ (∀ z, f z ≠ 0 → AdmitsPoint q W z) ∧
          ∀ (S : Fin m → Prop) [DecidablePred S],
            (cutMatrix S f).rank ≤ m.factorial * Nat.sqrt (volume W m) := by
  obtain ⟨x,base,inj,down⟩ := common_down B (fun j => (H j).space)
  obtain ⟨P,act⟩ := basis_sketch x
  refine ⟨x,base,inj,?_⟩
  rw [← act] at inj down ⊢
  intro j U sub proper u mem hu
  have lower := down j
  rw [space_image inj] at lower
  have sub' : U.map (P.act univ) ≤ (P.image (H j)).space := by
    rw [← space_image inj]
    exact Submodule.map_mono sub
  have prop' : IncludesProper (P.image (H j)) (U.map (P.act univ)) := by
    intro i hi v hv
    obtain ⟨w,hw,eq⟩ := local_onto inj ((H j).D i) v hv
    refine ⟨_,proper i hi w hw,?_⟩
    rw [P.split ((H j).sub i) ((H j).depends i) hw,eq]
    rfl
  have fail : P.act univ u ∉ U.map (P.act univ) := by
    rintro ⟨v,hv,eq⟩
    exact hu (inj eq ▸ hv)
  obtain ⟨f,kill,supp,zero,one⟩ := separator _ toLex sub' prop' _ (P.map_mem _ mem) fail
  obtain ⟨fit,rank⟩ := support (G:=P.image (H j)) (e:=toLex) hm hq sched (size j)
    (fixed j) lower kill (fun _ h => (h.2 (supp _ h.1)).elim)
    (fun z hz bad => (bad (supp z hz)).elim)
  exact ⟨f,fun v hv => zero _ (Submodule.mem_map_of_mem hv),one,fit,fun S _ =>
    (fullCut_rank (X:=fun _ : Fin m => Fin n) f S).ge.trans (rank _)⟩

private abbrev Slot (q : ℕ) (W : ℕ → ℕ) (σ : Equiv.Perm (Fin m)) (a : Fin m) :=
  Fin (W (σ a).val) ⊕ Fin q

private abbrev Output (m q : ℕ) (W : ℕ → ℕ) := Σ σ : Equiv.Perm (Fin m), ∀ a, Slot q W σ a

private theorem output_card (m q : ℕ) (W : ℕ → ℕ) :
    Fintype.card (Output m q W) = m.factorial * ∏ i ∈ range m, (W i + q) := by
  have eq (σ : Equiv.Perm (Fin m)) : Fintype.card (∀ a, Slot q W σ a) =
      ∏ i ∈ range m, (W i + q) := by
    rw [Fintype.card_pi,Finset.prod_range (fun i => W i + q)]
    simp only [Slot,Fintype.card_sum,Fintype.card_fin]
    exact Equiv.prod_comp σ (fun i : Fin m => W i.val + q)
  rw [Fintype.card_sigma]
  simp only [eq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul]

private def dot {X : Type} [Fintype X] (w : X → K) : Dual K (X → K) :=
  ∑ i, w i • LinearMap.proj i

private theorem dot_eq {X : Type} [Fintype X] (w u : X → K) :
    dot w u = ∑ i, w i * u i := by simp [dot,LinearMap.sum_apply]

private def weight (W : ℕ → ℕ) (R : (Fin n → K) →ₗ[K] (Fin q → K)) (x : Parameters m n → K)
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (i : Slot q W σ a) (v : Fin n) : K :=
  match i with
  | .inl k => if h : k.val < n then x (a,⟨k.val,h⟩,v) else 0
  | .inr k => R (Pi.single v 1) k

private def readout (W : ℕ → ℕ) (R : (Fin n → K) →ₗ[K] (Fin q → K)) (x : Parameters m n → K) :
    Table (Fin m) (Fin n) K →ₗ[K] (Output m q W → K) :=
  LinearMap.pi fun d => dot fun z => ∏ a, weight W R x d.1 a (d.2 a) (z a)

private theorem decode_row (R : (Fin n → K) →ₗ[K] (Fin q → K))
    (L : (Fin q → K) →ₗ[K] (Fin n → K)) (x : Parameters m n → K)
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (i : Fin n) (hi : i.val < W (σ a).val) :
    ∃ c : Slot q W σ a → K, ∀ v : Fin n,
      dot (fun k => x (a,i,k)) (Pi.single v 1 - L (R (Pi.single v 1))) =
      ∑ b, c b * weight W R x σ a b v := by
  let d := dot (fun k => x (a,i,k))
  obtain ⟨b,eq⟩ := JointKernel.coefficients (d.comp L)
  refine ⟨Sum.elim (Pi.single ⟨i.val,hi⟩ 1) (fun k => -b k),fun v => ?_⟩
  have ev : d (Pi.single v 1) = x (a,i,v) := by simp [d,dot_eq,Pi.single_apply]
  have h := eq (R (Pi.single v 1))
  rw [LinearMap.comp_apply] at h
  change d (_ - _) = _
  rw [map_sub,ev,h,Fintype.sum_sum_type]
  simp [weight,Pi.single_apply,ite_mul,sub_eq_add_neg,Finset.sum_neg_distrib]
  rw [sum_eq_single ⟨i.val,hi⟩]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem decode (R : (Fin n → K) →ₗ[K] (Fin q → K))
    (L : Fin m → (Fin q → K) →ₗ[K] (Fin n → K))
    (P : Sketch (univ : Finset (Fin m)) (Fin n) K)
    (pure : ∀ u, P.act univ (pureTable u) = pureTable (fun a => u a - L a (R (u a))))
    (x : Parameters m n → K) (T : Table (Fin m) (Fin n) K) (zero : readout W R x T = 0)
    (i : Positions m n) (fit : Fits W i) : axisChange x (P.act univ T) i = 0 := by
  let v := fun a => positionIndex a (i a)
  let σ := (Tuple.sort v).symm
  have bound (a) : (i a).val < W (σ a).val := by
    have h := (order_count_iff v (σ a) _).mp (fit (σ a))
    rwa [show Tuple.sort v (σ a) = a from (Tuple.sort v).apply_symm_apply a] at h
  choose c eq using fun a => decode_row R (L a) x σ a (i a) (bound a)
  let w (b : ∀ a, Slot q W σ a) := ∏ a, c a (b a)
  let U := (LinearMap.proj i).comp ((axisChange x).comp (P.act univ))
  let V : Dual K (Table (Fin m) (Fin n) K) := ∑ b, w b • (LinearMap.proj (Sigma.mk σ b)).comp
    (readout W R x)
  have delta (z : Positions m n) : U (Pi.single z 1) = V (Pi.single z 1) := by
    have single : (Pi.single z (1 : K)) = pureTable (fun a => Pi.single (z a) 1) := by
      funext y
      by_cases h : y = z
      · subst y; simp [pureTable]
      rw [Pi.single_eq_of_ne h]
      obtain ⟨a,ha⟩ := Function.ne_iff.mp h
      symm
      apply prod_eq_zero (mem_univ a)
      exact Pi.single_eq_of_ne ha _
    have change_pure (u : Fin m → Fin n → K) :
        axisChange x (pureTable u) i = ∏ a, dot (fun k => x (a,i a,k)) (u a) := by
      simp only [dot_eq,Fintype.prod_sum,prod_mul_distrib]
      rfl
    change axisChange x (P.act univ _) i = _
    conv_lhs => rw [single,pure,change_pure]
    simp only [eq,Fintype.prod_sum,prod_mul_distrib]
    simp [V,LinearMap.sum_apply,readout,dot_eq,Pi.single_apply,w]
  have same : U T = V T := by
    have expand : T = ∑ z, T z • (Pi.single z 1 : Table (Fin m) (Fin n) K) := by
      funext z; simp [Finset.sum_apply,Pi.single_apply]
    rw [expand,map_sum,map_sum]
    exact sum_congr rfl fun z _ => by rw [map_smul,map_smul,delta]
  exact same.trans (by simp [V,LinearMap.sum_apply,zero])

/-- Restore all singleton factors. Readings are common even though the
quotient splittings used to decode them depend on each failed system. -/
theorem restored_grid {r : A → ℕ} (B : Subfield K) [Infinite B] (hm : 2 ≤ m) (hq : 0 < q)
    (sched : Schedule q W) (H : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j < q) (u : A → Table (Fin m) (Fin n) K) :
    ∃ (D : Type) (_ : Fintype D) (P : Table (Fin m) (Fin n) K →ₗ[K] (D → K)),
      Fintype.card D = m.factorial * (∏ i ∈ range m, (W i + q)) ∧
      Fintype.card D ≤ m.factorial * (2^m * volume W m) ∧
      (∀ j, P (u j) ∈ (H j).space.map P ↔ u j ∈ (H j).space) ∧
      ∀ v : Table (Fin m) (Fin n) K, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  let Bad := {j // u j ∉ (H j).space}
  obtain ⟨R,L,P,G,hR,pure,fixed,out,inside⟩ := quotient_axes B hm
    (fun j : Bad => H j.val) (fun j => size _) (fun j => u j.val) (fun j => j.property)
  let U (j : Bad) := (P j).act univ (u j.val)
  obtain ⟨x,base,_,detect⟩ := common (r := fun j : Bad => r j.val + 1)
    B hm hq sched (fun j => (G j).pencil (U j) (on_univ _))
    (fun j => size j.val) (fun j => pencil_fixed hm (fixed j) (U j))
  refine ⟨Output m q W,inferInstance,readout W R x,output_card _ _ _,
    (output_card _ _ _).le.trans (restored_count sched m),?_,?_⟩
  · intro j
    refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
    rintro ⟨v,hv,eq⟩
    by_contra bad
    let b : Bad := ⟨j,bad⟩
    obtain ⟨f,zero,one,fit,_⟩ := detect b (G b).space (by rw [pencil_space]; exact le_sup_left)
      (pencil_proper (G b) (U b)) (U b)
      (by rw [pencil_space]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      (out b)
    apply one_ne_zero (α := K)
    rw [← one,← zero _ (inside b v hv)]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : f i = 0
    · simp [h]
    have read := decode R (L b) (P b) (pure b) x (u j - v)
      (W := W) (by rw [map_sub,eq,sub_self]) i (fit i h).2
    rw [map_sub,map_sub,Pi.sub_apply,sub_eq_zero] at read
    exact congrArg (f i * ·) read
  · intro v hv d
    rw [readout,LinearMap.pi_apply,dot_eq]
    apply B.sum_mem
    intro z _
    refine B.mul_mem (B.prod_mem fun a _ => ?_) (hv z)
    cases d.2 a with
    | inl i =>
      simp only [weight]
      split
      · exact base _
      · exact B.zero_mem
    | inr i =>
      apply hR
      intro b
      simp only [Pi.single_apply]
      split <;> simp

end Family

#check common
#print axioms common
#check restored_grid
#print axioms restored_grid
#check ceilRoot_le
#print axioms ceilRoot_le
#check paper_start
#print axioms paper_start
#check paper_next
#print axioms paper_next
#check paper_schedule
#print axioms paper_schedule
#check restored_count
#print axioms restored_count
#check permuted_rank
#print axioms permuted_rank
#check support
#print axioms support
#check normal
#print axioms normal
#check fresh
#print axioms fresh

/-! ### Schedule-specific detector and side budget

The width induction above charges a nonzero fibre directly by `fibre_price`
rather than constructing a new pivot system on its projected axes. Here we
transport its restored readings to an arbitrary active set. The original
`Block.cost` is a different bound: we take the minimum only after proving
a detector with the paper schedule alone. -/

def paperCost (q n : ℕ) := n.factorial * ∏ i ∈ range n, (paper q i + q)

def detectorCost (q n : ℕ) :=
  if 2 ≤ n then min (cost q n) (paperCost q n) else cost q n

theorem detector_le_cost (q n : ℕ) : detectorCost q n ≤ cost q n := by
  unfold detectorCost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem detector_le_paper (q : ℕ) (hn : 2 ≤ n) : detectorCost q n ≤ paperCost q n := by
  rw [detectorCost,ite_eq_left hn]
  exact min_le_right _ _

section Active
variable {I V F Z : Type} [Field F] {A : Finset I}

private def readAt (e : Fin m ≃ ↥A) (d : Fin n ≃ V) (o : Fin m)
    (z : Positions m n) (i : I) : V :=
  if h : i ∈ A then d (z (e.symm ⟨i,h⟩)) else d (z o)

/-- The free axis sets and both directions of the multiplier equations
are transported, not just the fixed factors. -/
private theorem relabel (e : Fin m ≃ ↥A) (d : Fin n ≃ V) (o : Fin m)
    (G : System A V F t) :
    ∃ H : System (univ : Finset (Fin m)) (Fin n) F t,
      ∀ T, On A T → ((LinearMap.funLeft F F (readAt e d o)) T ∈ H.space ↔ T ∈ G.space) := by
  let _ : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
  let D j := univ.filter (fun a => (e a).val ∈ G.D j)
  let R := LinearMap.funLeft F F (readAt e d o)
  let pack (x : I → V) (a : Fin m) := d.symm (x (e a).val)
  have agree (x : I → V) (i : I) (hi : i ∈ A) : x i = readAt e d o (pack x) i := by
    simp [pack,readAt,hi]
  let H : System (univ : Finset (Fin m)) (Fin n) F t := {
    D := D
    sub := fun _ => subset_univ _
    g := fun j => R (G.g j)
    depends := by
      intro j x y h
      apply G.depends j
      intro i hi
      obtain ⟨ha,hd⟩ := mem_sdiff.mp hi
      have no : e.symm ⟨i,ha⟩ ∉ D j := by simp [D,hd]
      simp only [readAt,dite_eq_left ha,h _ (mem_sdiff.mpr ⟨mem_univ _,no⟩)] }
  refine ⟨H,fun T hT => ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨u,hu,eq⟩ := (H.mem _).mp mem
    refine (G.mem T).mpr ⟨fun j x => u j (pack x),fun j x y h => ?_,?_⟩
    · apply hu j
      intro a ha
      exact congrArg d.symm (h _ (mem_filter.mp ha).2)
    · funext x
      have eq' := congrFun eq (pack x)
      change T (readAt e d o (pack x)) = _ at eq'
      rw [← hT x _ (agree x),Finset.sum_apply] at eq'
      rw [eq',Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      exact congrArg (· * u j (pack x))
        (G.depends j x _ fun i hi => agree x i (sdiff_subset hi)).symm
  · intro mem
    obtain ⟨u,hu,rfl⟩ := (G.mem _).mp mem
    refine (H.mem _).mpr ⟨fun j => R (u j),fun j x y h => ?_,?_⟩
    · apply hu j
      intro i hi
      have ha := G.sub j hi
      have hd : e.symm ⟨i,ha⟩ ∈ D j := by simp [D,hi]
      simp only [readAt,dite_eq_left ha,h _ hd]
    · rw [map_sum]
      exact sum_congr rfl fun _ _ => rfl

variable [Fintype V]

/-- The count here is exactly the padded paper boxes, not a comparison
with the separate joint-cut schedule. The questions can have different lengths. -/
theorem paper_family [Finite Z] {r : Z → ℕ} (B : Subfield F) [Infinite B]
    (hm : 2 ≤ A.card) (hq : 0 < q) (G : ∀ j, System A V F (r j))
    (size : ∀ j, r j < q) (T : Z → Table I V F) (dep : ∀ j, On A (T j)) :
    ∃ (D : Type) (_ : Fintype D) (P : Table I V F →ₗ[F] (D → F)),
      Fintype.card D = paperCost q A.card ∧
      Fintype.card D ≤ A.card.factorial * (2^A.card * volume (paper q) A.card) ∧
      (∀ j, P (T j) ∈ (G j).space.map P ↔ T j ∈ (G j).space) ∧
      ∀ v : Table I V F, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let d := (Fintype.equivFin V).symm
  let o : Fin A.card := ⟨0,by omega⟩
  let R := LinearMap.funLeft F F (readAt e d o)
  choose H mem using fun j => relabel e d o (G j)
  obtain ⟨D,inst,P,card,le,detect,base⟩ := restored_grid B hm hq (paper_schedule hq)
    H size (fun j => R (T j))
  refine ⟨D,inst,P.comp R,card,le,?_,fun v hv i => base (R v) (fun _ => hv _) i⟩
  intro j
  refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
  rintro ⟨v,hv,eq⟩
  exact (mem j _ (dep j)).mp ((detect j).mp
    ⟨R v,(mem j v ((G j).on_space hv)).mpr hv,eq⟩)

theorem paper_probe (hm : 2 ≤ A.card) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t (paperCost (t+1) A.card) := by
  intro Z _ G T dep bad
  obtain ⟨D,inst,P,card,_,detect,base⟩ := paper_family B hm (Nat.succ_pos t) G
    (fun _ => Nat.lt_succ_self t) T dep
  exact ⟨D,inst,P,card.le,fun j h => bad j ((detect j).mp h),base⟩

theorem detector [Fintype I] [Nonempty V] (A : Finset I) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t (detectorCost (t+1) A.card) := by
  unfold detectorCost
  split
  · rename_i hm
    rcases le_total (cost (t+1) A.card) (paperCost (t+1) A.card) with h | h
    · rw [min_eq_left h]; exact common_probe A t B
    rw [min_eq_right h]; exact paper_probe hm t B
  exact common_probe A t B

/-- The probes themselves require an infinite subfield. For arbitrary
ground fields, including finite ones, the coefficient operators extend
to a common overfield with infinitely many commuting scalars. Independence
there bounds the dimension back over the original field. -/
theorem detector_descent [Fintype I] [Nonempty V] [Fintype Z]
    (A : Finset I) (t : ℕ) (T : Z → V → Table I V F) :
    finrank F (Submodule.span F {y | Coefficient A t T y}) ≤
      Fintype.card Z * detectorCost (t+1) A.card := by
  obtain ⟨b,sub,spans,li⟩ := exists_linearIndependent F {y | Coefficient A t T y}
  let _ : Finite b := li.finite
  let _ : Fintype b := Fintype.ofFinite b
  rw [← spans,← (show Set.range ((↑) : b → V → F) = b from Subtype.range_coe),
    finrank_span_eq_card li]
  obtain ⟨r,dual⟩ := factor_dual _ li
  obtain ⟨K,_,h,d,c,G,H,f,lin,val,onH,out,mem⟩ :=
    combine_coefficients T (fun z : b => z.val) (fun z => sub z.property)
  obtain ⟨L,_,i,B,_,D,base,comm,ext⟩ := scalar_tower h d lin
  choose M reflect using fun z => transfer_failure i (le_refl t) (G z)
  let k := i.comp h
  let U (j : Z) (v : V) : Table I V L := fun x => k (T j v x)
  let W (z : b) : Table I V L := fun x => i (H z x)
  have good (z : b) : On A (W z) := fun x y e => congrArg i (onH z x y e)
  obtain ⟨X,_,P,size,keep,inside⟩ := detector A t B M W good
    (fun z hz => out z ((reflect z _).mp hz))
  let R (w : b) (j : Z) := ∑ v, k (r w v) • U j v
  have ground (w : b) (j : Z) (x : I → V) : R w j x ∈ B := by
    simp only [R,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact B.sum_mem fun v _ => B.mul_mem (base _) (base _)
  apply subfield_capacity B size (fun w j => P (R w j)) (fun w j => inside _ (ground w j))
  intro a ha hz z
  refine extract_row P (M z) (W z) (keep z) k B base (D z) (comm z) U
    (fun j => i (c z j)) (fun v => i (f z v)) ?_ r z ?_ a ha hz
  · intro v
    have m := (reflect z _).mpr (mem z v)
    convert m using 1
    funext x
    simp only [U,W,k,RingHom.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,map_sub,map_sum,map_mul]
  · intro w
    by_cases e : z = w <;>
      simpa [ext,val,k,e] using congrArg (fun x => i (h x)) (dual z w)

end Active

/-- The numerator and denominator of the *paper* volume exponent.
`c₂ = 2`, `c₃ = 7/2`, and `c₄₊ⱼ + 2 = (15/2)(3/2)^j`. -/
def denominator (n : ℕ) := 2^(n-4+1)

def numerator (n : ℕ) :=
  if n = 2 then 4 else if n = 3 then 7 else 15*3^(n-4) - 2*denominator n

theorem shifted (j : ℕ) : numerator (j+4) + 2*denominator (j+4) = 15*3^j := by
  have le := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) j
  simp only [numerator,ite_eq_right (show j+4 ≠ 2 by omega),ite_eq_right (show j+4 ≠ 3 by omega),
    denominator,Nat.add_sub_cancel,pow_succ]
  omega

private theorem orders (hn : 2 ≤ n) : n = 2 ∨ n = 3 ∨ ∃ j, n = j+4 := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨n-4,(Nat.sub_add_cancel h).symm⟩)

/-- Clearing the denominator gives `cₙ + 2 ≤ 2(3/2)^n` at every order. -/
theorem paper_upper_growth (n : ℕ) (hn : 2 ≤ n) :
    2^n * (numerator n + 2*denominator n) ≤ 2 * 3^n * denominator n := by
  rcases orders hn with rfl | rfl | ⟨j,rfl⟩
  · decide
  · decide
  rw [shifted,denominator,Nat.add_sub_cancel,pow_add,pow_add (3:ℕ),pow_succ]
  ring_nf
  omega

private theorem volume_growth (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℕ, ∀ q : ℕ, 0 < q → volume (paper q) n ^ denominator n ≤ C * q ^ numerator n := by
  rcases orders hn with rfl | rfl | ⟨j,rfl⟩
  · refine ⟨1,fun q _ => ?_⟩
    obtain ⟨a,b,_⟩ := paper_start q
    change volume (paper q) 2 ^ 2 ≤ 1 * q^4
    simp only [volume,prod_range_succ,prod_range_zero,one_mul,a,b]
    exact le_of_eq (by ring)
  · refine ⟨4,fun q _ => ?_⟩
    obtain ⟨a,b,c,_⟩ := paper_start q
    change volume (paper q) 3 ^ 2 ≤ 4 * q^7
    simp only [volume,prod_range_succ,prod_range_zero,one_mul,a,b,c]
    calc
      _ = 4 * q^6 * (Nat.sqrt q * Nat.sqrt q) := by ring
      _ ≤ 4 * q^6 * q := Nat.mul_le_mul_left _ (Nat.sqrt_le q)
      _ = _ := by ring
  obtain ⟨C,hC⟩ := growth j
  refine ⟨C,fun q hq => ?_⟩
  have h := hC q hq
  rw [← shifted j,pow_add q,mul_pow,← pow_mul q,mul_comm (q ^ (2 * 2 ^ (j+1))),
    ← mul_assoc C] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (2 * denominator (j+4)))
  simpa only [denominator,Nat.add_sub_cancel] using h

theorem paper_family_growth (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℕ, ∀ s q : ℕ, 0 < q →
      (s * paperCost q n)^denominator n ≤ s^denominator n * (C * q^numerator n) := by
  obtain ⟨C,hC⟩ := volume_growth n hn
  refine ⟨(n.factorial * 2^n)^denominator n * C,fun s q hq => ?_⟩
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  have le : paperCost q n ≤ n.factorial * 2^n * volume (paper q) n := by
    rw [mul_assoc]
    exact restored_count (paper_schedule hq) n
  refine (Nat.pow_le_pow_left le _).trans ?_
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (hC q hq)

/-- The same detector has both the direct paper growth and the sharper
joint-cut estimate. The second estimate is not an estimate on `paperCost`. -/
theorem detector_growth (n : ℕ) (hn : 2 ≤ n) :
    (2^n * (numerator n + 2*denominator n) ≤ 2 * 3^n * denominator n) ∧
    (∃ C : ℕ, ∀ s q : ℕ, 0 < q →
      (s * detectorCost q n)^denominator n ≤ s^denominator n * (C * q^numerator n)) ∧
    ∀ s q : ℕ, 0 < q → (s * detectorCost q n)^2 ≤
      (s * n.factorial)^2 * (8 * (n^n)^2 * q)^twicePower n := by
  obtain ⟨C,hC⟩ := paper_family_growth n hn
  exact ⟨paper_upper_growth n hn,⟨C,fun s q hq =>
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left s (detector_le_paper q hn)) _).trans (hC s q hq)⟩,
    fun s q hq => (Nat.pow_le_pow_left (Nat.mul_le_mul_left s (detector_le_cost q n)) _).trans
      (family_cost_square s q n hq hn)⟩

/-- A single constant per order, independent of the ground field, the
alphabet, the family and the threshold. No infinite ground-field hypothesis. -/
theorem coefficient_growth (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℕ, ∀ {I V F Z : Type} [Field F] [Fintype I] [Fintype V] [Nonempty V] [Fintype Z]
      (A : Finset I), A.card = n → ∀ (t : ℕ) (T : Z → V → Table I V F),
        (finrank F (Submodule.span F {y | Coefficient A t T y}))^denominator n ≤
          (Fintype.card Z)^denominator n * (C * (t+1)^numerator n) := by
  obtain ⟨C,hC⟩ := (detector_growth n hn).2.1
  refine ⟨C,?_⟩
  intro I V F Z _ _ _ _ _ A hA t T
  have le := detector_descent A t T
  rw [hA] at le
  exact (Nat.pow_le_pow_left le _).trans (hC _ _ (Nat.succ_pos t))

#check coefficient_growth
#print axioms coefficient_growth

/-- At five live axes the paper recurrence alone gives `37/4`, not `17/2`.
The sharp upper exponent uses the other detector and the existing forcing
theorem supplies the lower bound. -/
theorem detector_sharp_small (n r : ℕ) (h : (n = 4 ∧ r = 11) ∨ (n = 5 ∧ r = 17)) :
    (∀ s q : ℕ, 0 < q → (s * detectorCost q n)^2 ≤
      (s * n.factorial)^2 * (8 * (n^n)^2 * q)^r) ∧
    twicePower n = r ∧ (∃ K q₀ : ℕ, 0 < K ∧ ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → TwoList.Forcing n q s K) := by
  obtain ⟨upper,rest⟩ := sharp_small_orders n r h
  exact ⟨fun s q hq => (Nat.pow_le_pow_left (Nat.mul_le_mul_left s (detector_le_cost q n)) 2).trans
    (upper s q hq),rest⟩

#check detector_le_cost
#print axioms detector_le_cost
#check detector_le_paper
#print axioms detector_le_paper
#check paper_family
#print axioms paper_family
#check paper_probe
#print axioms paper_probe
#check detector
#print axioms detector
#check detector_descent
#print axioms detector_descent
#check shifted
#print axioms shifted
#check paper_upper_growth
#print axioms paper_upper_growth
#check paper_family_growth
#print axioms paper_family_growth
#check detector_growth
#print axioms detector_growth
#check detector_sharp_small
#print axioms detector_sharp_small
end SliceCore.Block.Joint.GridTest.WidthStep
