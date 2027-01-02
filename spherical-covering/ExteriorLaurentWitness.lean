module

public import ExteriorLaurentInput

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open JetAssembly

structure Witness where
  M : List Sample × List Sample
  G : List Sample × List Sample
  Q : ℕ → List Sample × List Sample
  Y : ℕ → List Sample × List Sample

namespace Witness

abbrev Row := List Sample × List Sample

def channels (stride w : ℕ) (r : Row) : Channels stride w :=
  ⟨r.1.map (Sample.plane stride w),r.2.map (Sample.plane stride w)⟩

def input (stride w : ℕ) (u : Witness) : Input stride w :=
  ⟨channels stride w u.M,channels stride w u.G,
    fun k => channels stride w (u.Q k),fun k => channels stride w (u.Y k)⟩

def RowValid (stride w : ℕ) (r : Row) : Prop :=
  r.1.all (Sample.valid stride w) ∧ r.2.all (Sample.valid stride w)

structure Valid (stride w : ℕ) (u : Witness) : Prop where
  M : RowValid stride w u.M
  G : RowValid stride w u.G
  Q : ∀ k, RowValid stride w (u.Q k)
  Y : ∀ k, RowValid stride w (u.Y k)

variable {stride w : ℕ} {u : Witness} {r : Row} {rs : List Row}

/-- Combine independent checks of consecutive blocks of T modes. -/
lemma valid_append {a b : List Sample} (ha : a.all (Sample.valid stride w))
    (hb : b.all (Sample.valid stride w)) : (a ++ b).all (Sample.valid stride w) := by
  rw [List.all_append,Bool.and_eq_true]
  exact ⟨ha,hb⟩

/-- Row indices start at one. Absent rows have empty series. -/
def row (rs : List Row) : ℕ → Row
  | 0 => ([],[])
  | k+1 => rs[k]?.getD ([],[])

def ofLists (M G : Row) (Q Y : List Row) : Witness := ⟨M,G,row Q,row Y⟩

def RowsValid (stride w : ℕ) (rs : List Row) : Prop := ∀ r ∈ rs, RowValid stride w r

lemma RowsValid.nil : RowsValid stride w [] := List.forall_mem_nil _

lemma RowsValid.cons (hr : RowValid stride w r) (hs : RowsValid stride w rs) :
    RowsValid stride w (r::rs) := List.forall_mem_cons.mpr ⟨hr,hs⟩

lemma RowsValid.row_valid (h : RowsValid stride w rs) (k : ℕ) :
    RowValid stride w (row rs k) := by
  cases k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k =>
    rw [row]
    cases e : rs[k]? with
    | none => exact ⟨rfl,rfl⟩
    | some r => exact h r (List.mem_of_getElem? e)

theorem valid_ofLists {M G : Row} {Q Y : List Row} (hM : RowValid stride w M)
    (hG : RowValid stride w G) (hQ : RowsValid stride w Q) (hY : RowsValid stride w Y) :
    (ofLists M G Q Y).Valid stride w := ⟨hM,hG,hQ.row_valid,hY.row_valid⟩

private lemma realizes_samples {l : List Sample} (h : l.all (Sample.valid stride w))
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ f, Realizes x y (l.map (Sample.plane stride w)) f := by
  induction l with
  | nil => exact ⟨_,Realizes.zero x y⟩
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨z,hz⟩ := Sample.realizes h.1 hx hy
    obtain ⟨_,c,hc,_⟩ := ih h.2
    exact ⟨_,z::c,.cons hz hc,rfl⟩

lemma RowValid.rep (h : RowValid stride w r) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ a : Pair, (channels stride w r).Rep x y a := by
  obtain ⟨p,hp⟩ := realizes_samples h.1 hx hy
  obtain ⟨q,hq⟩ := realizes_samples h.2 hx hy
  exact ⟨⟨p,q⟩,hp,hq⟩

theorem Valid.rep (h : u.Valid stride w) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ a : Approx, (u.input stride w).Rep x y a := by
  obtain ⟨M,hM⟩ := h.M.rep hx hy
  obtain ⟨G,hG⟩ := h.G.rep hx hy
  choose Q hQ using fun k => (h.Q k).rep hx hy
  choose Y hY using fun k => (h.Y k).rep hx hy
  exact ⟨⟨M,G,Q,Y⟩,hM,hG,hQ,hY⟩

end Witness
end SphericalCovering.AngularLoss.Exterior.C16.Laurent
