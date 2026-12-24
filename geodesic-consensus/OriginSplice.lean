module

public import OriginPayment
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset
open scoped Classical
noncomputable section

variable {I J K D : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq D]

private def cell (e : ((I ⊕ J) ⊕ D) ≃ K) (s : Finset D) (X : Finset I) (Y : Finset J) :=
  ((X.disjSum Y).disjSum s).image e

omit [DecidableEq I] [DecidableEq J] [DecidableEq D] in
private lemma size_cell (e : ((I ⊕ J) ⊕ D) ≃ K) (s : Finset D) (X : Finset I) (Y : Finset J) :
    (cell e s X Y).card = X.card + Y.card + s.card := by
  rw [cell,card_image_of_injective _ e.injective,card_disjSum,card_disjSum]

private lemma diff_sum (X U : Finset I) (Y V : Finset J) :
    X.disjSum Y \ U.disjSum V = (X \ U).disjSum (Y \ V) := by
  ext i; cases i <;> simp

private lemma distance (e : ((I ⊕ J) ⊕ D) ≃ K) (s : Finset D)
    (X U : Finset I) (Y V : Finset J) :
    (cell e s X Y \ cell e s U V).card = (X \ U).card + (Y \ V).card := by
  unfold cell
  rw [← image_sdiff _ _ e.injective,card_image_of_injective _ e.injective,diff_sum,diff_sum,
    card_disjSum,card_disjSum,sdiff_self]
  rfl

variable [Fintype K] {r : ℕ} {f : Word K → Bool}

private def tone (f : Word K → Bool) (e : ((I ⊕ J) ⊕ D) ≃ K) (s : Finset D)
    (X : Finset I) (Y : Finset J) := f (word (cell e s X Y))

private lemma right_arm [Fintype J] (band : Band f r 0) {e : ((I ⊕ J) ⊕ D) ≃ K}
    {s : Finset D} {X : Finset I} {Y : Finset J} (seven : Fintype.card J = 7)
    (size : X.card + 4 + s.card = r) (hy : Y.card = 4) (ok : GoodFour (tone f e s X) Y) :
    ∃ V : Finset J, V.card = 4 ∧ (Y \ V).card = 3 ∧
      Paid f (cell e s X Y) (cell e s X V) 6 6 := by
  obtain ⟨A,B,V,ha,hb,hv,a,b,c,cover,p,q,t⟩ := ok
  have pay {U W : Finset J} (hu : U.card = 4) (hw : W.card = 4) (step : (U \ W).card = 1)
      (eq : tone f e s X U = tone f e s X W) : Paid f (cell e s X U) (cell e s X W) 2 2 := by
    exact pay_same band (by rw [size_cell,hu,size]) (by rw [size_cell,hw,size])
      (by simp [distance,step]) eq
  have last := card_sdiff_add_card Y V
  rw [cover,card_univ,seven,hv] at last
  exact ⟨V,hv,by omega,((pay hy ha a p).join (pay ha hb b (p.symm.trans q))).join
    (pay hb hv c (q.symm.trans t))⟩

/-- A pair of middle vertices connected at full price, separated by n swaps. -/
def Run (f : Word K → Bool) (r n : ℕ) :=
  ∃ X Y : Finset K, X.card = r ∧ Y.card = r ∧ (X \ Y).card = n ∧ Paid f X Y (2*n) (2*n)

private lemma left_pay (band : Band f r 0) {e : ((I ⊕ J) ⊕ D) ≃ K} {s : Finset D}
    {Y : Finset J} {X U : Finset I} {k : ℕ} (size : k + Y.card + s.card = r)
    (hx : X.card = k) (hu : U.card = k) (step : (X \ U).card = 1)
    (eq : tone f e s X Y = tone f e s U Y) : Paid f (cell e s X Y) (cell e s U Y) 2 2 :=
  pay_same band (by rw [size_cell,hx,size]) (by rw [size_cell,hu,size])
    (by simp [distance,step]) eq

private lemma disjoint_count {X U : Finset I} (d : Disjoint X U) : (U \ X).card = U.card := by
  have e : U \ X = U := by
    ext i; rw [mem_sdiff]; exact and_iff_left_of_imp (fun h => disjoint_left.mp d.symm h)
  rw [e]

private lemma pair_run [Fintype I] [Fintype J] (band : Band f r 0) (e : ((I ⊕ J) ⊕ D) ≃ K)
    (s : Finset D) (five : Fintype.card I = 5) (seven : Fintype.card J = 7)
    (size : 2 + 4 + s.card = r) : Run f r 5 := by
  obtain ⟨⟨X,Y⟩,mem⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 40)
    (pair_junctions five seven (tone f e s)))
  simp only [pairJoins,junctions,mem_filter] at mem
  obtain ⟨left,right⟩ := mem.2
  obtain ⟨hX,A,U,ha,hu,a,b,d,p,q⟩ := mem_filter.mp left
  have hx := (mem_powersetCard.mp hX).2
  obtain ⟨hY,ok⟩ := mem_filter.mp right
  have hy := (mem_powersetCard.mp hY).2
  obtain ⟨V,hv,dist,back⟩ := right_arm band seven (by omega) hy ok
  have budget : 2 + Y.card + s.card = r := by omega
  have out := (left_pay band budget hx ha a p).join (left_pay band budget ha hu b (p.symm.trans q))
  exact ⟨cell e s U Y,cell e s X V,by rw [size_cell,hu,hy,size],by rw [size_cell,hx,hv,size],
    by rw [distance,disjoint_count d,hu,dist],out.reverse.join back⟩

private lemma triple_run [Fintype I] [Fintype J] (band : Band f r 0) (e : ((I ⊕ J) ⊕ D) ≃ K)
    (s : Finset D) (hi : Fintype.card I = 7) (hj : Fintype.card J = 7)
    (size : 3 + 4 + s.card = r) : Run f r 6 := by
  obtain ⟨⟨X,Y⟩,mem⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 35)
    (triple_junctions hi hj (tone f e s)))
  simp only [tripleJoins,junctions,mem_filter] at mem
  obtain ⟨left,right⟩ := mem.2
  obtain ⟨hX,A,B,U,ha,hb,hu,a,b,c,d,p,q,t⟩ := mem_filter.mp left
  have hx := (mem_powersetCard.mp hX).2
  obtain ⟨hY,ok⟩ := mem_filter.mp right
  have hy := (mem_powersetCard.mp hY).2
  obtain ⟨V,hv,dist,back⟩ := right_arm band hj (by omega) hy ok
  have budget : 3 + Y.card + s.card = r := by omega
  have out := ((left_pay band budget hx ha a p).join (left_pay band budget ha hb b (p.symm.trans q))).join
    (left_pay band budget hb hu c (q.symm.trans t))
  exact ⟨cell e s U Y,cell e s X V,by rw [size_cell,hu,hy,size],by rw [size_cell,hx,hv,size],
    by rw [distance,disjoint_count d,hu,dist],out.reverse.join back⟩

theorem twelve (size : Fintype.card K = 12) (band : Band f 6 0) : Well f 6 11 := by
  let e : ((Fin 5 ⊕ Fin 7) ⊕ Fin 0) ≃ K := Fintype.equivOfCardEq (by simp [size])
  obtain ⟨X,Y,hx,hy,d,p⟩ := pair_run band e ∅ (by simp) (by simp) (by simp)
  exact well_payment band size hx hy d rfl p

theorem fourteen (size : Fintype.card K = 14) (band : Band f 7 0) : Well f 7 13 := by
  let e : ((Fin 7 ⊕ Fin 7) ⊕ Fin 0) ≃ K := Fintype.equivOfCardEq (by simp [size])
  obtain ⟨X,Y,hx,hy,d,p⟩ := triple_run band e ∅ (by simp) (by simp) (by simp)
  exact well_payment band size hx hy d rfl p

theorem sixteen_run (size : Fintype.card K = 16) (band : Band f 8 0) : Run f 8 6 := by
  let e : ((Fin 7 ⊕ Fin 7) ⊕ Fin 2) ≃ K := Fintype.equivOfCardEq (by simp [size])
  exact triple_run band e {0} (by simp) (by simp) (by simp)

end
end GeodesicConsensus.Origins
