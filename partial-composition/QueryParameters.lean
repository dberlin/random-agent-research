module

public import QueryFinite
public import QueryFactorial

@[expose] public section
namespace PartialComposition.Quantum.Scale
variable {N s n : ℕ}

lemma saving (hs : 128 ≤ s) (n_eq : n = 2^s) (hi : N < 2*n) :
    2^N * (n^5)^n < ((2^32)^(64*s))^n := by
  calc
    _ = 2^(N+s*5*n) := by rw [pow_add,pow_mul 2 (s*5),pow_mul 2 s,← n_eq]
    _ < 2^(32*(64*s)*n) := Nat.pow_lt_pow_right (by decide) (by nlinarith)
    _ = _ := by rw [pow_mul 2 (32*(64*s)),pow_mul 2 32]

lemma list_size (n_eq : n = 2^s) (lo : n ≤ N) (two : 2 ≤ n) :
    2*n^5*2^(1024*s) ≤ N^1030 := by
  have bound (j d : ℕ) (hd : d = 6+j) : 2*n^5*n^j ≤ N^d := by
    rw [hd]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ two)).trans ?_
    rw [← pow_succ',← pow_add]
    exact Nat.pow_le_pow_left lo _
  rw [mul_comm 1024 s,pow_mul 2 s,← n_eq]
  exact bound 1024 1030 rfl

lemma lower (size : 2^128 ≤ N) {q : ℕ} (hard : N/2^64 ≤ 15*(q+1)*2) : N ≤ 2^71*q := by
  omega

lemma grade (hs : 128 ≤ s) (n_eq : n = 2^s) (lo : n ≤ N) (hi : N < 2*n) :
    (((cap n s).sqrt+1)*(1024*s))^2 ≤ 75497472*N*s := by
  obtain ⟨p,_,_,q⟩ := cap_facts hs n_eq hi
  have h := (ceiling p).2
  have m := Nat.mul_le_mul_right s (h.trans le_rfl)
  have b : ((cap n s).sqrt+1)^2*s ≤ 72*N := by linarith only [m,q,lo]
  calc
    _ = 1048576*(((cap n s).sqrt+1)^2*s)*s := by ring
    _ ≤ 1048576*(72*N)*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)
    _ = _ := by ring

def choice (size : 2^128 ≤ N) (hs : 128 ≤ s) (n_eq : n = 2^s) (lo : n ≤ N) (hi : N < 2*n) :
    Parameters N (1024*s) (n^5) (N/2^64) ((cap n s).sqrt+1) := by
  obtain ⟨p,c,l,_⟩ := cap_facts hs n_eq hi
  have room' : 2048*s ≤ n := by rw [n_eq]; exact (room hs).2
  have pos : 0 < n := by omega
  have ratio : N/2^64 ≤ n := by omega
  have budget : (N/2^64)^2*n ≤ n^5 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ratio 2)).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right pos (by decide)
  exact {
    t := 64*s
    r := 12+5*s
    b := n
    B := cap n s
    positive := pow_pos pos _
    horizon := by omega
    room := by omega
    slots := by omega
    ratio := by omega
    short := Nat.mul_div_le N _
    rows := Nat.le_self_pow (by decide) _
    budget := budget
    saving := saving hs n_eq hi
    fit := by omega
    aligned := ⟨256*s,by omega⟩
    distance := by omega
    alphabet := by rw [pow_add,mul_comm 5 s,pow_mul,← n_eq]; rfl
    floor := p
    cap := c
    large := l
    degree := (ceiling p).1 }

end PartialComposition.Quantum.Scale
