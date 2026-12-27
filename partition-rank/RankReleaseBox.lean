module

public import RankReleaseRays

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart Cube GraphWitness MvPolynomial Output

variable {k : ℕ} {E J X F : Type*} [Field F] [Fintype X]
  {l r : E → Axis k} {D : Finset X} {i : Fin k} {S : System k J X F}

def extend (Y : Set X) (w : Y → F) (b : X) := if h : b ∈ Y then w ⟨b,h⟩ else 0

theorem extend_sum (Y : Set X) [Fintype Y] (f : X → F) (w : Y → F) :
    (∑ b : Y, f b * w b) = ∑ b, f b * extend Y w b := by
  let g (b : X) := f b * extend Y w b
  have e := sum_subtype (F := (inferInstance : Fintype Y)) (univ.filter fun b => b ∈ Y)
    (fun b => by simp : ∀ b, b ∈ univ.filter (fun x => x ∈ Y) ↔ b ∈ Y) g
  calc
    _ = ∑ b : Y, g b := sum_congr rfl fun b _ => by simp [g,extend,b.property]
    _ = _ := e.symm.trans (sum_subset (subset_univ _) (fun b hb h => by
      have ne : b ∉ Y := fun h' => h (mem_filter.mpr ⟨hb,h'⟩)
      simp [g,extend,ne]))

omit [Fintype X] in
theorem cut_outer {Y : Set X} {M : J → X → F} {n : ℕ} (h : Rectangle M Set.univ Y n) :
    Outer (fun j (x : Y) => M j x) n := by
  obtain ⟨N,hn,e⟩ := h
  have eq : (fun j (x : Y) => M j x) = fun j (x : Y) => N j x := by
    ext j x; exact (e j (Set.mem_univ _) x x.property).symm
  rw [eq]; exact cols hn _

variable [Fintype J]
namespace Site
variable (G : Site S l r D i) {s : Finset (Fin k)}

def raw (s : Finset (Fin k)) (T : Tensor k X F) :=
  read s (adjust i G.p (G.matrix s) (form s T G.a))

theorem jet_entry (o : X) (hi : i ∉ s) (T : Tensor k X F) (z : Fin k → X → F)
    (x : Axis k → X) (b : X) :
    jet (fun j : s => z j) univ.toList
      (clear G.p (G.matrix s) (outputs i (form s T G.a)) x b) =
      part s (G.raw s T) z (Function.update x (some i) b) := by
  let R := form s T G.a
  let V := adjust i G.p (G.matrix s) R
  let y := Function.update x (some i) b
  have on : On (frozen s) V := adjust_on hi _ _ (locality _ _)
  have e : V y = clear G.p (G.matrix s) (outputs i R) x b := by
    unfold V adjust y
    rw [Function.update_self]; exact clear_local _ _ (locality _ _) (fun j _ n => Function.update_of_ne n _ _) _
  rw [← e]
  apply jet_read o V y _ z
  intro w; apply on
  rintro (_|j) hj
  · rfl
  · have h : j ∉ s := fun hm => hj ⟨⟨j,hm⟩,rfl⟩
    simp [fill,h]

theorem interpolate (o : X) {B : Box k X} (hb : Admissible l r B) (fr : Free G.L B)
    (hi : i ∉ s) (hs : Focus S (insert i s)) (T : Tensor k X F) (z : Fin k → X → F)
    (hz : System.Supported (B ∘ some) z) (sol : G.next.Solves (RingHom.id F) z)
    (Δ : Finset F) (n : ℕ) (budget : (G.p.n + (n+1)) * s.card < Δ.card * (n+1)) :
    ∃ (K : Type) (_ : Fintype K) (L : K → X → F),
      Fintype.card K ≤ 2^s.card * (2^s.card * n) ∧
      ∀ v, applyRow L v = 0 → ∃ w : Samples (↥s) Δ → X → F,
        (∀ y b, b ∉ G.A (some i) ∪ B (some i) → w y b = 0) ∧
        (∀ y, applyRow (S.M (RingHom.id F) (G.blend s z y.1 y.2) i) (w y) = 0) ∧
        ∑ y, slice i (part s T (G.blend s z y.1 y.2)) (w y) =
          slice i (part s (G.raw s T) z) (clip (B (some i)) v) := by
  let Y := G.A (some i) ∪ B (some i)
  let d : Y → X := Subtype.val
  let p (j : Fin G.p.n) : Y := ⟨G.p.v j,Or.inl (G.piv j)⟩
  let M := (G.matrix s).submatrix id d
  let V := (outputs i (form s T G.a)).submatrix id d
  let u (j : s) := z j
  let a (y : Samples (↥s) Δ) := G.blend s z y.1 y.2
  have me (y : Samples (↥s) Δ) (j : J) (b : Y) :
      sample Δ u M y j b = S.M (RingHom.id F) (a y) i j b := G.matrix_eval z y.1 y.2 j b
  have ve (y : Samples (↥s) Δ) (x : Axis k → X) (b : Y) :
      sample Δ u V y x b = part s T (a y) (Function.update x (some i) b.val) :=
    G.form_eval T z y.1 y.2 _
  obtain ⟨ok,old⟩ := G.enlarged hb fr
  have low (y : Samples (↥s) Δ) : Outer (sample Δ u M y) (Fintype.card (Fin G.p.n)) := by
    rw [Fintype.card_fin,show sample Δ u M y = fun j b => S.M (RingHom.id F) (a y) i j b.val from
      funext fun j => funext (me y j)]
    exact cut_outer (G.best _ ok old _ (G.supported hz s y.1 y.2) (G.solves hi sol y.1 y.2))
  obtain ⟨K,inst,L,card,rep⟩ := Output.interpolate u M V G.p.u p Δ n (G.invertible s)
    (fun t j b => G.matrix_degree hs z t j b) (fun t x b => form_degree G.a z T t _)
    low (by simpa using budget)
  let H (v : X → F) (b : Y) := clip (B (some i)) v b
  let A (j : K) := clip (B (some i)) (extend Y (L j))
  refine ⟨K,inst,A,by simpa using card,?_⟩
  intro v hv
  have ker : applyRow L (H v) = 0 := by
    funext j
    refine Eq.trans ?_ (congrFun hv j)
    have e (b : Y) : L j b * H v b = clip (B (some i)) v b * L j b := mul_comm _ _
    simp only [applyRow,e]
    rw [extend_sum Y (clip (B (some i)) v) (L j)]
    exact sum_congr rfl fun b _ => by by_cases h : b ∈ B (some i) <;> simp [A,clip,h,mul_comm]
  obtain ⟨w,hw,eq⟩ := rep _ ker
  refine ⟨fun y => extend Y (w y),fun _ b h => by simp [extend,show b ∉ Y from h],?_,?_⟩
  · intro y; funext j
    have e := congrFun (hw y) j
    simp only [applyRow,me] at e
    exact (extend_sum Y (S.M (RingHom.id F) (a y) i j) (w y)).symm.trans e
  have left (y : Samples (↥s) Δ) : applyRow (sample Δ u V y) (w y) =
      slice i (part s T (a y)) (extend Y (w y)) := by
    ext x; simp only [applyRow,ve]
    exact extend_sum Y (fun b => part s T (a y) (Function.update x (some i) b)) (w y)
  simp only [left] at eq
  refine eq.trans ?_
  ext x
  have e (b : Y) : remainder u M V G.p.u p x b =
      part s (G.raw s T) z (Function.update x (some i) b.val) := G.jet_entry o hi T z x b
  have eh : extend Y (H v) = clip (B (some i)) v := by
    funext b
    by_cases h : b ∈ Y
    · simp [extend,h,H]
    · simp [extend,h,clip,show b ∉ B (some i) from fun m => h (Or.inr m)]
  simp only [applyRow,e]
  rw [extend_sum Y (fun b => part s (G.raw s T) z (Function.update x (some i) b)) (H v),eh]
  rfl

end Site
end PartitionRank.Release
end
