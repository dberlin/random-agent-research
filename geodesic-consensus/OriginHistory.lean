module

public import OriginPlacement

@[expose] public section

namespace GeodesicConsensus.Origins.Erasure
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [DecidableEq K] {r n : ℕ} {H : Finset (Finset K)} {f : Finset K → Bool}

/-- A monochromatic path on surviving vertices. We require distance equal
to length for the finished path, so no site can enter or leave twice. -/
inductive Path (H : Finset (Finset K)) (f : Finset K → Bool) (r : ℕ) :
    Finset K → Finset K → ℕ → Prop where
  | edge {X Y : Finset K} : X.card = r → Y.card = r → X ∉ H → Y ∉ H → (X \ Y).card = 1 → f X = f Y →
      Path H f r X Y 1
  | join {X Y Z m n} : Path H f r X Y m → Path H f r Y Z n → Path H f r X Z (m+n)

lemma Path.reverse {X Y} (p : Path H f r X Y n) : Path H f r Y X n := by
  induction p with
  | edge hx hy x y step eq => exact .edge hy hx y x (reverse_step (hx.trans hy.symm) step) eq.symm
  | join _ _ a b => rw [Nat.add_comm]; exact b.join a

def Strip (H : Finset (Finset K)) (f : Finset K → Bool) (r n : ℕ) :=
  ∃ X Y : Finset K, (X \ Y).card = n ∧ Path H f r X Y n

/-- After six monochromatic swaps a seventh may switch. All eight vertices
must survive; the distance seven condition covers the entire history. -/
def Seven (H : Finset (Finset K)) (f : Finset K → Bool) :=
  ∃ X Y Z : Finset K, Path H f 8 X Y 6 ∧ Z.card = 8 ∧ Z ∉ H ∧
    (Y \ Z).card = 1 ∧ (X \ Z).card = 7

variable {I J D : Type} [DecidableEq I] [DecidableEq J] [DecidableEq D]
  {e : ((I ⊕ J) ⊕ D) ≃ K} {s : Finset D} {X : Finset I} {Y : Finset J}

lemma across (e : ((I ⊕ J) ⊕ D) ≃ K) (s t : Finset D) (X U : Finset I) (Y V : Finset J) :
    (cell e s X Y \ cell e t U V).card = (X \ U).card + (Y \ V).card + (s \ t).card := by
  unfold cell
  rw [← image_sdiff _ _ e.injective,card_image_of_injective _ e.injective,diff_sum,diff_sum,
    card_disjSum,card_disjSum]

private lemma left {k : ℕ} (size : k + Y.card + s.card = r)
    (live : ∀ T : Finset I, T.card = k → cell e s T Y ∉ H) {T U : Finset I}
    (ht : T.card = k) (hu : U.card = k) (step : (T \ U).card = 1)
    (eq : f (cell e s T Y) = f (cell e s U Y)) : Path H f r (cell e s T Y) (cell e s U Y) 1 :=
  .edge (by rw [size_cell,ht,size]) (by rw [size_cell,hu,size]) (live T ht) (live U hu)
    (by simp [distance,step]) eq

private lemma right [Fintype J] (seven : Fintype.card J = 7) (size : X.card + 4 + s.card = r)
    (live : ∀ T : Finset J, T.card = 4 → cell e s X T ∉ H) (hy : Y.card = 4)
    (h : GoodFour (fun T => f (cell e s X T)) Y) :
    ∃ V : Finset J, V.card = 4 ∧ (Y \ V).card = 3 ∧ Path H f r (cell e s X Y) (cell e s X V) 3 := by
  obtain ⟨A,B,V,ha,hb,hv,a,b,c,p,q,u,v⟩ := h
  have go {T U : Finset J} (ht : T.card = 4) (hu : U.card = 4) (step : (T \ U).card = 1)
      (eq : f (cell e s X T) = f (cell e s X U)) : Path H f r (cell e s X T) (cell e s X U) 1 :=
    .edge (by rw [size_cell,ht,size]) (by rw [size_cell,hu,size]) (live T ht) (live U hu)
      (by simp [distance,step]) eq
  have last := card_sdiff_add_card Y V
  rw [p,card_univ,seven,hv] at last
  exact ⟨V,hv,by omega,((go hy ha a q).join (go ha hb b (q.symm.trans u))).join
    (go hb hv c (u.symm.trans v))⟩

variable [Fintype I] [Fintype J]

lemma five (seven : Fintype.card J = 7) (size : 2 + 4 + s.card = r)
    (row : ∀ T : Finset I, T.card = 2 → cell e s T Y ∉ H) (col : ∀ T : Finset J, T.card = 4 → cell e s X T ∉ H)
    (l : X ∈ pairStarts (fun T => f (cell e s T Y)))
    (h : Y ∈ fourStarts (fun T => f (cell e s X T))) : Strip H f r 5 := by
  obtain ⟨mem,A,U,ha,hu,a,b,d,p,q⟩ := mem_filter.mp l
  have hx := (mem_powersetCard.mp mem).2
  obtain ⟨memY,hy⟩ := mem_filter.mp h
  have wy := (mem_powersetCard.mp memY).2
  obtain ⟨V,_,dist,back⟩ := right (r := r) seven (by omega) col wy hy
  have sz : 2 + Y.card + s.card = r := by omega
  have out := (left sz row hx ha a p).join (left sz row ha hu b (p.symm.trans q))
  exact ⟨cell e s U Y,cell e s X V,by rw [distance,sdiff_eq_self_of_disjoint d.symm,hu,dist],
    out.reverse.join back⟩

lemma six (seven : Fintype.card J = 7) (size : 3 + 4 + s.card = r)
    (row : ∀ T : Finset I, T.card = 3 → cell e s T Y ∉ H) (col : ∀ T : Finset J, T.card = 4 → cell e s X T ∉ H)
    (l : X ∈ starts (fun T => f (cell e s T Y)))
    (h : Y ∈ fourStarts (fun T => f (cell e s X T))) :
    ∃ (U : Finset I) (V : Finset J), U.card = 3 ∧ V.card = 4 ∧ X.card = 3 ∧ Y.card = 4 ∧
      (U \ X).card = 3 ∧ (Y \ V).card = 3 ∧ Path H f r (cell e s U Y) (cell e s X V) 6 := by
  obtain ⟨mem,A,B,U,ha,hb,hu,a,b,c,d,p,q,t⟩ := mem_filter.mp l
  have hx := (mem_powersetCard.mp mem).2
  obtain ⟨memY,hy⟩ := mem_filter.mp h
  have wy := (mem_powersetCard.mp memY).2
  obtain ⟨V,hv,dist,back⟩ := right (r := r) seven (by omega) col wy hy
  have sz : 3 + Y.card + s.card = r := by omega
  have out := ((left sz row hx ha a p).join (left sz row ha hb b (p.symm.trans q))).join
    (left sz row hb hu c (q.symm.trans t))
  exact ⟨U,V,hu,hv,hx,wy,by rw [sdiff_eq_self_of_disjoint d.symm,hu],dist,out.reverse.join back⟩

end
end GeodesicConsensus.Origins.Erasure
