module

public import TwoLayers

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S x : Word I} {r n : ℕ} {f : Word I → Bool}

/-- Recouple at the deletion vertex only. The insertion may use a different
    relabelling, but its endpoint is the next pair's actual starting vertex. -/
theorem paired_order (band : Band f r 0) (size : Fintype.card I = 2*r) (wt : ones x = r)
    (del : (unused S x true).card = n) (ins : (unused S x false).card = n) :
    ∃ t : Fin n → Switch S, (∑ k, (t k).scale⁻¹) = splitSum r n ∧
      (∀ k, (t k).q = r+1 ∧ (t k).q - (t k).k = n-k.val) ∧
      ∀ (s : Word I) (p : ℕ → Perm I), S ∘ p 0 = s →
      (∀ k, (t k).Compatible s (p k.val) (p (k.val+1))) →
      ∃ q : List I, q.Nodup ∧ Remaining s (x ∘ p 0) q ∧ Zig (x ∘ p 0) true q ∧
        (swapLoss f (x ∘ p 0) q : ℝ) = ∑ k, (t k).fee (p k.val) (p (k.val+1)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨Fin.elim0,by simp [splitSum],fun k => Fin.elim0 k,?_⟩
    intro s p start _
    refine ⟨[],List.nodup_nil,?_,by simp [Zig],by simp [swapLoss]⟩
    intro a
    rw [← start]
    simp only [List.not_mem_nil,false_iff,Function.comp_apply]
    intro eq
    have empty : unused S x (S (p 0 a)) = ∅ := by
      cases S (p 0 a) <;> exact card_eq_zero.mp (by assumption)
    have mem : p 0 a ∈ unused S x (S (p 0 a)) := mem_filter.mpr ⟨mem_univ _,eq,rfl⟩
    rw [empty] at mem
    exact notMem_empty _ mem
  | succ n ih =>
    obtain ⟨i,xi,si,rest,stay⟩ := pick del
    have more : (unused S (flip x i) false).card = n+1 := (congrArg Finset.card stay).trans ins
    obtain ⟨j,yj,sj,tail,keep⟩ := pick more
    have yi : flip x i i = false := by simp [flip,xi]
    have opp : S i ≠ S j := by simp [si,sj]
    have z : Zig x true [i,j] := by simp [Zig,xi,yj]
    have weight := ones_flip x i
    simp [xi,wt] at weight
    have count : Fintype.card (Sites (flip x i) false) = r+1 := by
      have := (site_counts (flip x i)).2
      omega
    let u := nextSwitch f (flip x i) false i j yi yj opp
    obtain ⟨t,price,sizes,go⟩ := ih (z.pair.1.trans wt) ((congrArg Finset.card keep).trans rest) tail
    refine ⟨Fin.cons u t,?_,?_,?_⟩
    · rw [Fin.sum_univ_succ,splitSum_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,price]
      change turnWeight S (flip x i) false + splitSum r n = _
      rw [turn_price,count,more,add_comm]
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [Fin.cons_zero]
        refine ⟨count,?_⟩
        have pop := (site_counts (splitWord S (flip x i) false)).2
        rw [unused_sites,more] at pop
        change Fintype.card (Sites (flip x i) false) - ones (splitWord S (flip x i) false) = n+1-0
        omega
      · simpa only [Fin.cons_succ,Fin.val_succ,Nat.add_sub_add_right] using sizes j
    intro s p start ok
    have e : u.Compatible s (p 0) (p 1) := by simpa only [Fin.cons_zero,Fin.val_zero] using ok 0
    have same : flip x i ∘ p 0 = flip x i ∘ p 1 := e.2.2
    obtain ⟨q,nd,rem,zig,eq⟩ := go s (fun n => p (n+1)) e.2.1 (fun k => by
      simpa only [Fin.cons_succ,Fin.val_succ] using ok k.succ)
    let a := (p 0).symm i
    let c := (p 1).symm j
    have first : flip (x ∘ p 0) a = flip x i ∘ p 1 := (relabel x i (p 0)).trans same
    have second : flip (flip x i ∘ p 1) c = flip (flip x i) j ∘ p 1 := relabel _ _ _
    have xa : (x ∘ p 0) a = true := by simp [a,xi]
    have yc : (flip x i ∘ p 1) c = false := by simp [c,yj]
    have sa : s a = true := by rw [← start]; simp [a,si]
    have sc : s c = false := by rw [← e.2.1]; simp [c,sj]
    change Remaining s (flip (flip x i) j ∘ p 1) q at rem
    rw [← second] at rem
    obtain ⟨nd',rem'⟩ := prepend (yc.trans sc.symm) nd rem
    rw [← first] at rem'
    obtain ⟨nd'',rem''⟩ := prepend (xa.trans sa.symm) nd' rem'
    refine ⟨a::c::q,nd'',rem'',?_,?_⟩
    · rw [Zig,first,Zig,second]; exact ⟨xa,yc,zig⟩
    rw [swapLoss,Nat.cast_add,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
    congr 1
    · have low : f (flip x i ∘ p 1) = false := by
        apply band.1
        have perm : ones (flip x i ∘ p 1) = ones (flip x i) :=
          Equiv.sum_comp (p 1) (fun k => (flip x i k).toNat)
        omega
      change _ = (jump (u.mark i (p 0)) (u.mark j (p 1)) : ℝ)
      rw [show u.mark i (p 0) = _ from read_mark f _ _ _ _ yi yj opp i yi (p 0),
        show u.mark j (p 1) = _ from read_mark f _ _ _ _ yi yj opp j yj (p 1),same]
      simp only [neighbour,low,ite_true]
      simp only [← first,flip_twice,a,c]
    · rw [first,second]; exact eq

/-- Both moment estimates use the same physical order and charges. -/
theorem paired_bill (band : Band f r 0) (size : Fintype.card I = 2*r) :
    ∃ (S : Word I) (t : Fin r → Switch S), ones S = r ∧
      (∑ k, (t k).scale⁻¹) = splitSum r r ∧
      (∀ k, (t k).q = r+1 ∧ (t k).q - (t k).k = r-k.val) ∧
      ∀ s ∈ layer I (ones S), (deficit f s : ℝ) ≤ ∑ k, (t k).charge s := by
  obtain ⟨S,hS⟩ := layer_nonempty (J := I) (w := r) (by omega)
  have wt := mem_layer.mp hS
  have ins : (unused S S false).card = r := by
    rw [initial]; have := (site_counts S).2; omega
  obtain ⟨t,price,sizes,go⟩ := paired_order band size wt
    ((initial S true).trans ((site_counts S).1.trans wt)) ins
  refine ⟨S,t,wt,price,sizes,?_⟩
  intro s hs
  apply Switch.bill t hs
  intro p start ok
  obtain ⟨q,nd,rem,zig,eq⟩ := go s p start ok
  rw [start] at rem zig eq
  have all : Full q := ⟨nd,fun a => (rem a).mpr rfl⟩
  rw [← eq]
  exact_mod_cast band.one_loss size ((mem_layer.mp hs).trans wt) all zig

/-- Theorem 3, even dimension. One split sum, with no launch loss. -/
theorem one_layer (band : Band f r 0) (size : Fintype.card I = 2*r) (pos : 0 < r) :
    layerMean r (fun s => Real.exp ((deficit f s : ℝ)^2 / (32 * ((r:ℝ)+1)))) ≤ 2 := by
  obtain ⟨S,t,wt,price,_,bill⟩ := paired_bill band size
  have h := exp_bill (fun k => (t k).toTurn) (fun s => (deficit f s : ℝ))
    (fun s hs => ⟨by positivity,bill s hs⟩)
  rw [wt,price] at h
  have p := splitSum_pos pos
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun s _ => Real.exp_le_exp.mpr ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [split_sum r])

end
end GeodesicConsensus.Reference
