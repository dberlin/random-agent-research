module
public import QMix
@[expose] public section
namespace MissingWord.Quantum.Block
open Matrix Finset
open scoped Classical
noncomputable section
variable {X T : Type} [Fintype T] {n a j J c m : ℕ}

abbrev Family (X T : Type) (n : ℕ) := X → X → T → Program n

def Implements (c : ℕ) (p : Family X T n) := ∀ d (v : Stream X (T × Wire n)),Shared d v →
    Shared (d+c) (fun x y (i : T × Wire n) => (p x y i.1).act (fun z => v x y (i.1,z)) i.2)

theorem Implements.thenDo {u : ℕ} {p q : Family X T n} (l : Implements c p) (r : Implements u q) :
    Implements (c+u) (fun x y t => .seq (p x y t) (q x y t)) := by
  intro d v h; rw [← Nat.add_assoc]
  convert r _ _ (l _ _ h) using 1
  funext x y i; rw [Program.act]

theorem mixStep (h : m≤n) : Implements (2*m) (fun _ _ : X => fun _ : T => Program.mix (n:=n) m) := by
  intro d v r; rw [two_mul,← Nat.add_assoc]; exact r.mix h

theorem phaseStep (f g : X → T → Input n) (s : T → Seed n J) (l : j<J) :
    Implements (2*(j+10)) (fun x y t => Program.phase (marks (f x t) (g y t) (s t) j)) := by
  intro d v r; rw [two_mul,← Nat.add_assoc]
  convert r.phase (fun x i => hash (s i.1 ⟨j,l⟩) (f x i.1 i.2))
    (fun y i z => z=hash (s i.1 ⟨j,l⟩) (g y i.1 i.2)) using 1
  funext x y i; simp only [Program.act,marks,dite_eq_left l]; split <;> simp_all

def work (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 3*work n a j + 2*(j+10) + 2*width n a j

theorem compile (a : ℕ) (f g : X → T → Input n) (s : T → Seed n J) (h : j≤J) :
    Implements (work n a j) (fun x y t => circuit a (marks (f x t) (g y t) (s t)) j) ∧
    Implements (work n a j) (fun x y t => (circuit a (marks (f x t) (g y t) (s t)) j).rev) := by
  induction j with
  | zero => exact ⟨mixStep (m:=0) (Nat.zero_le _),mixStep (m:=0) (Nat.zero_le _)⟩
  | succ j ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have t := phaseStep f g s (j:=j) h
    have b := mixStep (X:=X) (T:=T) (m:=width n a j) (min_le_left ..)
    rw [work]; constructor
    · rw [show 3*work n a j+2*(j+10)+2*width n a j =
          work n a j+2*(j+10)+(work n a j+(2*width n a j+work n a j)) by omega]
      exact (p.thenDo t).thenDo (q.thenDo (b.thenDo p))
    · rw [show 3*work n a j+2*(j+10)+2*width n a j =
          (work n a j+2*width n a j+work n a j)+(2*(j+10)+work n a j) by omega]
      have e (u : Program n) : u.rev.rev=u := by induction u <;> simp [Program.rev, *]
      simp only [circuit,Program.rev,e]
      exact ((q.thenDo b).thenDo p).thenDo (t.thenDo q)

theorem work_bound (n a j : ℕ) : work n a j ≤ 3*(a+10)*3^j := by
  suffices work n a j+(2*j+3)*(a+10) ≤ 3*(a+10)*3^j by omega
  induction j with
  | zero => simp [work]
  | succ j ih =>
    rw [work,pow_succ]
    have w : width n a j ≤ a*(j+1) := min_le_right ..
    nlinarith

theorem Program.scale_act (p : Program n) (x : ℝ) (v : Vec n) :
    p.act (fun i => x*v i) = fun i => x*p.act v i := by
  induction p generalizing v with
  | phase f => funext i; simp only [act]; split <;> ring
  | mix m => funext i; simp only [act,reflect,mean,← mul_sum]; ring
  | seq p q l r => rw [act,l,r]; rfl

theorem runSearch {v : Stream X T} (p : Shared c v) (f g : X → T → Input n)
    (s : T → Seed n J) (a : ℕ) :
    Shared (c+n+work n a J) (fun x y (i : T × Wire n) => v x y i.1*scale (Wire n)*
      state a (marks (f x i.1) (g y i.1) (s i.1)) J i.2) := by
  have z := (compile a f g s le_rfl).1 _ _ (p.adjoin (Function.Embedding.refl _))
  have l (p : Program n) (x : ℝ) : p.act (fun _ => x) = fun i => x*p.act (fun _ => 1) i := by
    simpa only [mul_one] using p.scale_act x (fun _ => 1)
  convert z using 1
  funext x y i; dsimp only; rw [l]; rfl

#print axioms compile
#print axioms work_bound
#print axioms runSearch
end
end MissingWord.Quantum.Block
