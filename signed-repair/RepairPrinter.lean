module
public import RepairGap
public import RepairTable
@[expose] public section
namespace SignedRepair
open Finset

/-- Loop work on the indexed adjacency matrix. A unit is an indexed scalar
    operation; scans charge by the size of the scanned set, not by output size.
    No clique witness, table on the cube or noncomputable orientation is used. -/
structure Run (α : Type) where
  value : α
  cost : ℕ

namespace Run
variable {α : Type}

def total (S : Finset α) (f : α → Run ℕ) : Run ℕ :=
  ⟨∑ i ∈ S, (f i).value, 1 + ∑ i ∈ S, (1 + (f i).cost)⟩

theorem total_bound {S : Finset α} {f : α → Run ℕ} {m t : ℕ} (hs : S.card ≤ m)
    (h : ∀ i ∈ S, (f i).cost ≤ t) : (total S f).cost ≤ 1 + m*(1+t) := by
  have he := sum_le_card_nsmul S (fun i => 1+(f i).cost) (1+t) (fun i hi => Nat.add_le_add_left (h i hi) _)
  rw [smul_eq_mul] at he
  exact Nat.add_le_add_left (he.trans (Nat.mul_le_mul_right _ hs)) _
end Run

/-- Distinct rows are stored as a finite list without order; integer counts
    use a single common denominator. -/
structure Sparse (I : Type) where
  rows : Finset (Row I × ℤ)
  den : ℕ

namespace Graph
variable {n k r : ℕ} (g : Graph n)

def greedyRun (S : Finset (V n k)) : List (V n k) → Run (Finset (V n k))
  | [] => ⟨S,1⟩
  | i :: l =>
    letI : Decidable (∀ j ∈ S, edge g i j = false) :=
      Finset.decidableDforallFinset (s := S) (p := fun j _ => edge g i j = false)
    let u := greedyRun (if ∀ j ∈ S, edge g i j = false then insert i S else S) l
    ⟨u.value, 8*(S.card+1) + u.cost⟩

theorem greedy_run (S : Finset (V n k)) (l : List (V n k)) :
    (greedyRun g S l).value = extend g S l ∧
    (greedyRun g S l).cost ≤ 1 + l.length * (8*(n+k+2)) := by
  induction l generalizing S with
  | nil => simp [greedyRun,extend]
  | cons i l ih =>
    obtain ⟨he,hc⟩ := ih (if ∀ j ∈ S, edge g i j = false then insert i S else S)
    have hs := S.card_le_univ
    simp [V] at hs
    have dec : Finset.decidableDforallFinset (s := S) (p := fun j _ => edge g i j = false) =
        (inferInstance : Decidable (∀ j ∈ S, edge g i j = false)) := Subsingleton.elim _ _
    simp only [greedyRun,extend,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [dec,he]
    exact ⟨rfl,by omega⟩

def pairRun : Item n k r → Item n k r → Run ℕ
  | .inl i, .inl j => ⟨if i = j ∨ edge g i j then 0 else 1, 8⟩
  | .inl i, .inr p | .inr p, .inl i =>
    let u := greedyRun g (seed g p) (order n k)
    ⟨if i ∈ u.value then 0 else 1, 8 + u.cost + u.value.card⟩
  | .inr p, .inr q => ⟨if p = q then 0 else k-1, 8⟩

def pairBudget (v : ℕ) := 8 + (1 + v * (8*(v+1))) + v

theorem pair_run (i j : Item n k r) : (pairRun g i j).value = charge g i j ∧
    (pairRun g i j).cost ≤ pairBudget (n+k+1) := by
  have cross' (p : H n k r) : (greedyRun g (seed g p) (order n k)).value = members g p ∧
      8 + (greedyRun g (seed g p) (order n k)).cost + (greedyRun g (seed g p) (order n k)).value.card ≤
      pairBudget (n+k+1) := by
    obtain ⟨he,hc⟩ := greedy_run g (seed g p) (order n k)
    have hv := (greedyRun g (seed g p) (order n k)).value.card_le_univ
    simp [V] at hv
    have hl : (order n k).length = n+k+1 := by simp [order]
    rw [hl] at hc
    exact ⟨he,Nat.add_le_add (Nat.add_le_add_left hc _) hv⟩
  rcases i with i|p <;> rcases j with j|q
  · exact ⟨rfl,by simp only [pairRun,pairBudget]; omega⟩
  · exact ⟨by simp only [pairRun,charge,(cross' q).1],(cross' q).2⟩
  · exact ⟨by simp only [pairRun,charge,(cross' p).1],(cross' p).2⟩
  · exact ⟨rfl,by simp only [pairRun,pairBudget]; omega⟩

def totals (S : Finset (Item n k r)) : Run (ℕ × ℕ) :=
  let t := Run.total S fun i => Run.total S (pairRun g i)
  ⟨(∑ i ∈ S, wt i,t.value / 2),4 + 2*S.card + t.cost⟩

def totalBudget (m : ℕ) := 4 + 2*m + (1 + m*(1+(1 + m*(1+pairBudget m))))

theorem totals_spec (S : Finset (Item n k r)) :
    (totals g S).value = ((game g k r).W S,(game g k r).Q S) := by
  simp only [totals,Run.total,fun i j => (pair_run g i j).1]
  change (_, (∑ i ∈ S, ∑ j ∈ S, (game g k r).q i j) / 2) = _
  rw [Game.doubled,Nat.mul_div_cancel_left _ (by decide)]; rfl

theorem totals_bound {m : ℕ} (hv : n+k+1 ≤ m) (hi : Fintype.card (Item n k r) ≤ m)
    (S : Finset (Item n k r)) : (totals g S).cost ≤ totalBudget m := by
  have hs := S.card_le_univ.trans hi
  have hp (i j : Item n k r) : (pairRun g i j).cost ≤ pairBudget m :=
    (pair_run g i j).2.trans (by unfold pairBudget; gcongr)
  exact Nat.add_le_add (by gcongr) (Run.total_bound hs (fun i _ => Run.total_bound hs (fun j _ => hp i j)))

def keep (u : Row (Item n k r)) : Run Bool :=
  let t := totals g u.2.2
  let ok := match u.1,u.2.1 with
    | false,false => decide (t.value.1 + t.value.2 = 0)
    | true,true => decide (t.value.1 = k + t.value.2)
    | _,_ => decide (t.value.2 = 0)
  ⟨ok,4 + t.cost⟩

theorem keep_spec (u : Row (Item n k r)) : (keep g u).value = true ↔ (game g k r).tight u := by
  rcases u with ⟨a,b,S⟩
  cases a <;> cases b <;> simp [keep,totals_spec,Game.tight,game]

def slots (m : ℕ) := 4 * (2 + m * (m*m))

def annotate {I : Type} [Fintype I] [DecidableEq I] (Z : Finset (Row I)) (c : ℕ) : Sparse I :=
  ⟨insert (Game.z,(-1:ℤ)) (Z.image fun u => (u,(c:ℤ))), c * Z.card - 1⟩

theorem annotate_spec {I : Type} [Fintype I] [DecidableEq I] (G : Game I) (d : Finset I)
    (hm : 0 < G.M) (u : Row I) (a : ℤ) :
    (u,a) ∈ (annotate (G.Z d) G.C).rows ↔ a = G.counts d u ∧ a ≠ 0 := by
  have hz := G.oneNegative d hm
  have hp : (G.C:ℤ) ≠ 0 := by have := G.cap; omega
  simp only [annotate,mem_insert,mem_image,Prod.mk.injEq]
  by_cases hu : u = Game.z
  · subst u; simp [hz.1,hz.2.2]; omega
  · rw [hz.2.1 _ hu]
    by_cases h : u ∈ G.Z d <;> simp [hu,h]
    omega

/-- Four layers; generate singletons and pairs via repeated indices. Charge
    full-width row generation, pairwise deduplication and serialization even
    for failed candidates. The last scan handles z and the common count. -/
def printRun (k r : ℕ) : Run (Sparse (Item n k r)) :=
  let m := Fintype.card (Item n k r)
  let A := Game.candidates (D n k r)
  let Z := A.filter fun u => (keep g u).value
  let t := totals g (univ : Finset (Item n k r))
  let c : ℕ := 1000 * (m+2)^4 * (1 + (t.value.1 + t.value.2))
  ⟨annotate Z c,
    (slots m + 1)^2 * (16*(m+2)) + (∑ u ∈ A, (keep g u).cost) + t.cost + 32⟩

theorem prints (k r : ℕ) :
    (printRun g k r).value.den = (game g k r).denom (D n k r) ∧
    (∀ u a, (u,a) ∈ (printRun g k r).value.rows ↔
      a = (game g k r).counts (D n k r) u ∧ a ≠ 0) := by
  let G := game g k r
  let d := D n k r
  have he : ((Game.candidates d).filter fun u => (keep g u).value) = G.Z d := by
    ext u; simp only [Game.Z,mem_filter,keep_spec]; rfl
  have id : (printRun g k r).value = annotate (G.Z d) G.C := by
    unfold printRun; dsimp only; rw [he,totals_spec]; rfl
  rw [id]
  exact ⟨rfl, annotate_spec G d (positive g k r)⟩

def size (n r : ℕ) := (2*n+1) + (2*n+1)*((2*n+1)*(r+1))
def work (m : ℕ) := (slots m + 1)^2 * (16*(m+2)) + slots m * (4 + totalBudget m) + totalBudget m + 32
def countBudget (m : ℕ) := 1000 * (m+2)^4 * (1 + (m*m + m*(m*m)))

theorem size_bound (hk : k ≤ n) (r : ℕ) :
    n+k+1 ≤ size n r ∧ Fintype.card (Item n k r) ≤ size n r := by
  have he : n+k+1 ≤ 2*n+1 := by omega
  constructor
  · exact he.trans (Nat.le_add_right _ _)
  · simp [Item,V,size]; gcongr

theorem slots_bound {I : Type} [Fintype I] [DecidableEq I] (d : Finset I) {m : ℕ}
    (hi : Fintype.card I ≤ m) : (Game.candidates d).card ≤ slots m := by
  have ht : (Game.small (I := I)).card ≤ 1 + m*(m*m) := by
    unfold Game.small
    apply (card_union_le _ _).trans
    rw [card_singleton]
    exact Nat.add_le_add_left (card_image_le.trans (by simp; gcongr)) _
  have hs := (card_insert_le d Game.small).trans (Nat.add_le_add_right ht 1)
  simp only [Game.candidates,card_product,card_univ,Fintype.card_bool,slots]; omega

theorem runtime (hk : k ≤ n) (r : ℕ) : (printRun g k r).cost ≤ work (size n r) := by
  obtain ⟨hv,hi⟩ := size_bound hk r
  have h := slots_bound (D n k r) hi
  have hs := sum_le_card_nsmul (Game.candidates (D n k r)) (fun u => (keep g u).cost)
    (4 + totalBudget (size n r)) (fun u _ => Nat.add_le_add_left (totals_bound g hv hi _) _)
  rw [smul_eq_mul] at hs
  have hsum := hs.trans (Nat.mul_le_mul_right _ h)
  simp only [printRun,work]
  have ht := totals_bound g hv hi univ
  unfold slots at *
  gcongr

theorem count_bound (hk : k ≤ n) (r : ℕ) : (game g k r).C ≤ countBudget (size n r) := by
  let m := size n r
  obtain ⟨hv,hi⟩ := size_bound hk r
  have hkm : k ≤ m := by unfold m; omega
  have hw : (game g k r).W univ ≤ m*m := by
    have hl (i : Item n k r) (_ : i ∈ univ) : (game g k r).w i ≤ m := by
      rcases i with _|_ <;> simp [game,wt] <;> unfold m at * <;> omega
    have he := sum_le_card_nsmul univ _ m hl
    rw [card_univ,smul_eq_mul] at he
    exact he.trans (Nat.mul_le_mul_right _ hi)
  have hq : (game g k r).Q univ ≤ m*(m*m) := by
    have hl (i j : Item n k r) : (game g k r).q i j ≤ m := by
      rcases i with _|_ <;> rcases j with _|_ <;> simp only [game,charge] <;> split <;> unfold m at * <;> omega
    have hb (i : Item n k r) (_ : i ∈ univ) : (∑ j, (game g k r).q i j) ≤ m*m := by
      have he := sum_le_card_nsmul univ _ m (fun j _ => hl i j)
      rw [card_univ,smul_eq_mul] at he
      exact he.trans (Nat.mul_le_mul_right _ hi)
    have he := sum_le_card_nsmul univ _ (m*m) hb
    rw [card_univ,smul_eq_mul,Game.doubled] at he
    exact (show (game g k r).Q univ ≤ 2*(game g k r).Q univ by omega).trans
      (he.trans (Nat.mul_le_mul_right _ hi))
  unfold Game.C Game.M countBudget
  exact Nat.mul_le_mul (by gcongr) (Nat.add_le_add_left (Nat.add_le_add hw hq) _)
end Graph
end SignedRepair
