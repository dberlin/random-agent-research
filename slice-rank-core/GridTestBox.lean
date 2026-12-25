module

public import GridRanks
public import JointBasis
public import JointFlat

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset Module

variable {n t q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}
  {σ : Equiv.Perm (Fin 4)} {P : Set (Positions 4 n)}

def pt {V : Type} (σ : Equiv.Perm (Fin 4)) (a b c d : V) : Fin 4 → V :=
  fun i => ![a,b,c,d] (σ.symm i)

@[simp] theorem pt_at {V : Type} (σ : Equiv.Perm (Fin 4)) (a b c d : V) (i : Fin 4) :
    pt σ a b c d (σ i) = ![a,b,c,d] i := by simp [pt]

@[simp] theorem pt_read {V : Type} (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → V) :
    pt σ (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = x := by
  funext a
  obtain ⟨i,rfl⟩ := σ.surjective a
  rw [pt_at]
  fin_cases i <;> rfl

theorem lower (down : Down positionIndex P) {a b c d x y i j : Fin n}
    (h : pt σ a b c d ∈ P) (ax : x ≤ a) (by' : y ≤ b) (ci : i ≤ c) (dj : j ≤ d) :
    pt σ x y i j ∈ P := by
  apply down _ h
  intro k
  obtain ⟨l,rfl⟩ := σ.surjective k
  rw [pt_at,pt_at]
  apply Nat.succ_le_succ
  fin_cases l
  · exact ax
  · exact by'
  · exact ci
  · exact dj

def pairs (P : Set (Positions 4 n)) (σ : Equiv.Perm (Fin 4)) (q : ℕ) :=
  univ.filter fun p : Fin n × Fin n =>
    ∃ i j : Fin n, q ≤ i.val ∧ q ≤ j.val ∧ pt σ p.1 p.2 i j ∈ P

def grid (P : Set (Positions 4 n)) (σ : Equiv.Perm (Fin 4)) (q : ℕ) : Finset (ℕ × ℕ) :=
  (pairs P σ q).image fun p => (p.1.val+1,p.2.val+1)

theorem mem_grid {a b i j : Fin n} (hi : q ≤ i.val) (hj : q ≤ j.val)
    (h : pt σ a b i j ∈ P) : (a.val+1,b.val+1) ∈ grid P σ q :=
  mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,i,j,hi,hj,h⟩,rfl⟩

theorem grid_down (down : Down positionIndex P) (σ : Equiv.Perm (Fin 4)) (q : ℕ) :
    FullPair.GridRanks.Down (grid P σ q) := by
  intro x y x' y' hx hy h
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
  obtain ⟨i,j,hi,hj,hit⟩ := (mem_filter.mp hab).2
  have ex : a.val = x := Nat.succ.inj (congrArg Prod.fst eq)
  have ey : b.val = y := Nat.succ.inj (congrArg Prod.snd eq)
  exact mem_grid hi hj (lower down hit (x := ⟨x',by omega⟩) (y := ⟨y',by omega⟩)
    (hx.trans ex.ge) (hy.trans ey.ge) le_rfl le_rfl)

/-- Any injective array of pivots whose axes are coded by `H` letters
must be interpolated by the restrictions of the actual free multipliers. -/
private theorem capacity {H : ℕ} (pos : 0 < H) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (letter : Fin 4 → Fin H → Fin n) (code : (Fin H × Fin H × Fin H) → Fin 4 → Fin H)
    (inj : Function.Injective fun v => fun a => letter a (code v a))
    (full : ∀ v, (fun a => letter a (code v a)) ∈ pivots G e) : H ≤ t := by
  let emb := fun v => fun a => letter a (code v a)
  let L : ((Σ j : Fin t, (↥(G.D j) → Fin H)) → K) →ₗ[K] ((Fin H × Fin H × Fin H) → K) :=
    { toFun := fun c v => ∑ j, G.g j (emb v) * c ⟨j, fun a => code v a.val⟩
      map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum,mul_left_comm] }
  have onto : Function.Surjective L := by
    intro w
    let f := Function.extend emb w (fun _ => 0)
    obtain ⟨g, hg⟩ := pivotRestriction_surjective (reading e) G.space (fun j => f (e.symm j.val))
    obtain ⟨u, hu, repr⟩ := (G.mem _).mp g.property
    let c := fun p : Σ j : Fin t, (↥(G.D j) → Fin H) =>
      u p.1 (fun a => letter a (if h : a ∈ G.D p.1 then p.2 ⟨a, h⟩ else ⟨0,pos⟩))
    refine ⟨c, ?_⟩
    funext v
    have hit := congrFun hg ⟨e (emb v), full v⟩
    change g.val (e.symm (e (emb v))) = f (e.symm (e (emb v))) at hit
    rw [Equiv.symm_apply_apply] at hit
    refine Eq.trans ?_ (hit.trans (inj.extend_apply w (fun _ => 0) v))
    rw [repr, Finset.sum_apply (M := fun _ => K) (emb v) univ (fun j => G.g j * u j)]
    change (∑ j, G.g j (emb v) * c ⟨j, fun a => code v a.val⟩) =
      ∑ j, G.g j (emb v) * u j (emb v)
    refine sum_congr rfl fun j _ => congrArg (G.g j (emb v) * ·) ?_
    apply hu j
    intro a ha
    simp only [dite_eq_left ha,emb]
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_pi,Fintype.card_sigma,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe] at dim
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
  exact dim.trans ((sum_le_sum (g := fun _ => H ^ 2) fun j _ =>
    Nat.pow_le_pow_right pos (by have := fixed j; omega)).trans (by simp [pow_two]))

/-- If there were `t+1` high-pair fibres, their first two coordinates could
both be coded by the same fibre label. Downward closure supplies a full
`(t+1)²` square over each label. No prior low-axis support bound is needed. -/
theorem grid_size (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (σ : Equiv.Perm (Fin 4)) :
    (grid (pivots G e) σ q).card ≤ t := by
  refine card_image_le.trans ?_
  by_contra! many
  let S := pairs (pivots G e) σ q
  let H := t+1
  have le : H ≤ Fintype.card ↥S := by rw [Fintype.card_coe]; exact many
  let z := fun k : Fin H => (Fintype.equivFin ↥S).symm (Fin.castLE le k)
  have hz (k) := (mem_filter.mp (z k).property).2
  have hn : H ≤ n := by
    obtain ⟨i,_,hi,_,_⟩ := hz 0
    exact Nat.succ_le_of_lt ((size.trans hi).trans_lt i.isLt)
  let l (k : Fin H) := pt σ (z k).val.1 (z k).val.2 (Fin.castLE hn k) (Fin.castLE hn k)
  let code := fun v : Fin H × Fin H × Fin H => pt σ v.1 v.1 v.2.1 v.2.2
  let emb := fun v => fun a => l (code v a) a
  have eq (v) : emb v = pt σ (z v.1).val.1 (z v.1).val.2
      (Fin.castLE hn v.2.1) (Fin.castLE hn v.2.2) := by
    funext a
    obtain ⟨i,rfl⟩ := σ.surjective a
    simp only [emb,code,l,pt_at]
    fin_cases i <;> rfl
  apply (Nat.lt_succ_self t).not_ge
  apply capacity (e := e) (Nat.succ_pos t) fixed (fun a k => l k a) code
  · intro u v h
    change emb u = emb v at h
    rw [eq,eq] at h
    have h' (i : Fin 4) := congrFun h (σ i)
    simp only [pt_at] at h'
    have h₀ : z u.1 = z v.1 := Subtype.ext (Prod.ext (h' 0) (h' 1))
    exact Prod.ext (Fin.castLE_injective le ((Fintype.equivFin ↥S).symm.injective h₀))
      (Prod.ext (Fin.castLE_injective hn (h' 2)) (Fin.castLE_injective hn (h' 3)))
  · intro v
    change emb v ∈ pivots G e
    rw [eq]
    obtain ⟨i,j,hi,hj,h⟩ := hz v.1
    exact lower down h le_rfl le_rfl
      ((Nat.le_of_lt_succ v.2.1.isLt).trans (size.trans hi))
      ((Nat.le_of_lt_succ v.2.2.isLt).trans (size.trans hj))

theorem low_pair (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) {a b i j : Fin n}
    (hi : q ≤ i.val) (hj : q ≤ j.val) (h : pt σ a b i j ∈ pivots G e) :
    a.val < q ∧ b.val < q := by
  have card := (grid_size size fixed down σ).trans size
  have mem := mem_grid hi hj h
  have low := grid_down down σ q
  constructor
  · have l : (range (a.val+1)).card ≤ (grid (pivots G e) σ q).card := by
      apply card_le_card_of_injOn (fun x => (x+1,b.val+1))
      · exact fun _ hx => low (Nat.le_of_lt_succ (mem_range.mp hx)) le_rfl mem
      · exact fun _ _ _ _ eq => Nat.succ.inj (congrArg Prod.fst eq)
    rw [card_range] at l
    exact l.trans card
  · have l : (range (b.val+1)).card ≤ (grid (pivots G e) σ q).card := by
      apply card_le_card_of_injOn (fun y => (a.val+1,y+1))
      · exact fun _ hy => low le_rfl (Nat.le_of_lt_succ (mem_range.mp hy)) mem
      · exact fun _ _ _ _ eq => Nat.succ.inj (congrArg Prod.snd eq)
    rw [card_range] at l
    exact l.trans card

#check grid_size
#print axioms grid_size
#check low_pair
#print axioms low_pair
end SliceCore.Block.Joint.GridTest
