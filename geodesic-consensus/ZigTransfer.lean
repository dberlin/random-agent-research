module

public import ReferenceFlow
public import Repairs

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I]

/-- The unused sites can be recognized without retaining their order. -/
def Remaining (S x : Word I) (l : List I) := ∀ a, a ∈ l ↔ x a = S a

lemma advance {S x : Word I} {i : I} {l : List I} (h : Remaining S x (i :: l)) (fresh : i ∉ l) :
    Remaining S (flip x i) l := by
  intro a
  by_cases e : a = i
  · subst a; simp [flip,fresh,(h i).mp (by simp)]
  · simpa [flip,e] using h a

lemma relabel (x : Word I) (i : I) (σ : Perm I) : flip (x ∘ σ) (σ.symm i) = flip x i ∘ σ := by
  funext a; simp only [flip,Function.comp_apply,Equiv.eq_symm_apply]

variable [Fintype I] {S x : Word I} {i j : I} {b : Bool} {l : List I}

lemma split_nontrivial {X : Type} [Fintype X] (z : Word X) (a c : X) (diff : z a ≠ z c) :
    0 < ones z ∧ ones z < Fintype.card X := by
  rw [ones_card,Fintype.card_subtype]
  have pair (u v : X) (hu : z u = true) (hv : z v = false) :
      0 < (univ.filter (fun i => z i = true)).card ∧
      (univ.filter (fun i => z i = true)).card < Fintype.card X := by
    refine ⟨card_pos.mpr ⟨u,by simp [hu]⟩,?_⟩
    rw [← card_univ]
    exact card_lt_card ⟨filter_subset _ _,fun sub => by simpa [hv] using sub (mem_univ v)⟩
  cases ha : z a <;> cases hc : z c
  · exact (diff (ha.trans hc.symm)).elim
  · exact pair c a hc ha
  · exact pair a c ha hc
  · exact (diff (ha.trans hc.symm)).elim

/-- At an ineligible centre give all candidates the same tag. -/
def neighbour (f : Word I → Bool) (b : Bool) (y : Word I) (a : I) :=
  if f y = b then f (flip y a) else false

def nextSwitch (f : Word I → Bool) (Y : Word I) (b : Bool) (i j : I)
    (hi : Y i = b) (hj : Y j = b) (opp : S i ≠ S j) : Switch S :=
  let h := split_nontrivial (splitWord S Y b) ⟨i,hi⟩ ⟨j,hj⟩ opp
  { Y := Y, b := b, red := fun y => univ.filter fun a => neighbour f b y a.val = true,
    left := h.1, right := h.2, i := i, j := j, hi := hi, hj := hj, opp := opp }

lemma read_mark (f : Word I → Bool) (Y : Word I) (b : Bool) (i j : I)
    (hi : Y i = b) (hj : Y j = b) (opp : S i ≠ S j) (a : I) (ha : Y a = b) (σ : Perm I) :
    (nextSwitch f Y b i j hi hj opp).mark a σ = neighbour f b (Y ∘ σ) (σ.symm a) := by
  apply Bool.eq_iff_iff.mpr
  simp [Turn.mark,Turn.label,nextSwitch,ha]
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [Fintype I] in
private lemma turn_cost (f : Word I → Bool) (x : Word I) (b : Bool) (u v : I) :
    turn b (f x) (f (flip x u)) (f (flip (flip x u) v)) =
      jump (neighbour f (!b) (flip x u) u) (neighbour f (!b) (flip x u) v) := by
  by_cases e : f (flip x u) = !b <;> simp [turn,neighbour,e,jump]

def turnWeight (S Y : Word I) (b : Bool) :=
  let k := ones (splitWord S Y b)
  (Real.sqrt (min k (Fintype.card (Sites Y b) - k) : ℕ))⁻¹

def budget (S x : Word I) (b : Bool) : List I → ℝ
  | i :: j :: p => turnWeight S (flip x i) (!b) + budget S (flip x i) (!b) (j :: p)
  | _ => 0

/-- Sum any vertex price over the interior turns of this physical template. -/
def tour (g : Word I → Bool → ℝ) (x : Word I) (b : Bool) : List I → ℝ
  | i :: j :: p => g (flip x i) (!b) + tour g (flip x i) (!b) (j :: p)
  | _ => 0

/-- Each compatible sequence yields a genuine order. Its first site is the
    incoming mark for the next induction step, not a new independent draw. -/
theorem replay (f : Word I → Bool) (rem : Remaining S x (i :: l))
    (nd : (i :: l).Nodup) (zig : Zig x b (i :: l)) :
    ∃ t : Fin l.length → Switch S, (∑ k, (t k).scale⁻¹) = budget S x b (i :: l) ∧
      (∀ k y, (t k).red y = univ.filter fun a => neighbour f (t k).b y a.val = true) ∧
      (∀ g, (∑ k, g (t k).Y (t k).b) = tour g x b (i :: l)) ∧
      ∀ (s : Word I) (p : ℕ → Perm I), S ∘ p 0 = s →
      (∀ k, (t k).Compatible s (p k.val) (p (k.val+1))) →
      ∃ q : List I, let r := (p 0).symm i :: q
        r.Nodup ∧ Remaining s (x ∘ p 0) r ∧ Zig (x ∘ p 0) b r ∧
        (turns f (x ∘ p 0) b r : ℝ) = ∑ k, (t k).fee (p k.val) (p (k.val+1)) := by
  induction l generalizing x i b with
  | nil =>
    refine ⟨Fin.elim0,by simp [budget],fun k => Fin.elim0 k,by simp [tour],?_⟩
    intro s p start _
    refine ⟨[],by simp,?_,?_,by simp [turns]⟩
    · intro a; rw [← start]
      simpa [Equiv.eq_symm_apply] using rem (p 0 a)
    · rw [Zig] at zig; simp [Zig,zig.1]
  | cons j l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ne : i ≠ j := fun e => fresh (by simp [e])
    have second := zig.second ne
    rw [Zig] at zig
    have hi : flip x i i = !b := by simp [flip,zig.1]
    have hj : flip x i j = !b := by simp [flip,Ne.symm ne,second]
    have opp : S i ≠ S j := by
      rw [← (rem i).mp (by simp),← (rem j).mp (by simp),zig.1,second]
      cases b <;> decide
    let u := nextSwitch f (flip x i) (!b) i j hi hj opp
    obtain ⟨t,price,labels,fees,go⟩ := ih (advance rem fresh) tail zig.2
    simp only [List.length_cons]
    refine ⟨Fin.cons u t,?_,?_,?_,?_⟩
    · rw [budget,Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,price]; rfl
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · intro y; rw [Fin.cons_zero]; rfl
      · rw [Fin.cons_succ]; exact labels j
    · intro g
      rw [tour,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,fees]; rfl
    intro s p start ok
    have e : u.Compatible s (p 0) (p 1) := by simpa only [Fin.cons_zero,Fin.val_zero] using ok 0
    have same : flip x i ∘ p 0 = flip x i ∘ p 1 := e.2.2
    obtain ⟨q,unique,rest,z,eq⟩ := go s (fun n => p (n+1)) e.2.1 (fun k => by
      simpa only [Fin.cons_succ,Fin.val_succ] using ok k.succ)
    let a := (p 0).symm i
    let c := (p 1).symm j
    have bit : (x ∘ p 0) a = b := by simp [a,zig.1]
    have unused : (x ∘ p 0) a = s a := by
      rw [← start]; simpa [a] using (rem i).mp (by simp)
    have step : flip (x ∘ p 0) a = flip x i ∘ p 1 := (relabel x i (p 0)).trans same
    change Remaining s (flip x i ∘ p 1) (c :: q) at rest
    rw [← step] at rest
    refine ⟨c :: q,List.nodup_cons.mpr ⟨?_,unique⟩,?_,?_,?_⟩
    · rw [rest a]; simp only [flip,ite_true,unused]; cases s a <;> decide
    · change Remaining s (x ∘ p 0) (a :: c :: q)
      intro d
      by_cases h : d = a
      · subst d; exact iff_of_true (by simp) unused
      · simpa [h,flip] using rest d
    · rw [Zig]; refine ⟨bit,?_⟩; rw [step]; exact z
    · change (turns f (x ∘ p 0) b (a :: c :: q) : ℝ) = _
      rw [turns,Nat.cast_add,turn_cost,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
      congr 1
      · change _ = (jump (u.mark i (p 0)) (u.mark j (p 1)) : ℝ)
        rw [show u.mark i (p 0) = _ from read_mark f _ _ _ _ hi hj opp i hi (p 0),
          show u.mark j (p 1) = _ from read_mark f _ _ _ _ hi hj opp j hj (p 1),same,step]
      · rw [step]; exact eq

/-- Two free layers: no assumption about a coupling or optimal path remains.
    The input template is one fixed full alternating order, not one per start. -/
theorem two_template {r : ℕ} {f : Word I → Bool} (band : Band f r 1)
    (weight : ones S = r + b.toNat) (full : Full (i :: l)) (zig : Zig S b (i :: l)) :
    layerMean (ones S) (fun s => Real.exp (((deficit f s - 2 : ℕ) : ℝ)^2 /
      (4 * budget S S b (i :: l)^2))) ≤ 2 := by
  have rem : Remaining S S (i :: l) := fun a => iff_of_true (full.2 a) rfl
  obtain ⟨t,price,_,_,go⟩ := replay f rem full.1 zig
  rw [← price]
  apply Switch.moment t _ (by intros; positivity)
  intro s hs p start ok
  obtain ⟨q,nd,remaining,z,eq⟩ := go s p start ok
  rw [start] at remaining z eq
  have all : Full ((p 0).symm i :: q) := ⟨nd,fun a => (remaining a).mpr rfl⟩
  have loss := band.two_loss ((mem_layer.mp hs).trans weight) all z
  rw [← eq]
  exact_mod_cast (show deficit f s - 2 ≤ turns f s b ((p 0).symm i :: q) by omega)

end
end GeodesicConsensus.Reference
