module

public import ToeplitzOrder

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
variable {m n M w : ℕ}

/- Bit model: the source bank is an explicit array of literal lists,
   whose addresses, lengths and data move one bit at a time. The five
   counters run in nested order, resetting lower counters on rollover.
   Product lists are traversal order; no indexing into an exponential
   function space. Code conversion uses binary shifts, masks and packing
   (`finFunctionFinEquiv`), and the output port appends sequentially.
   A word slot pays 32 B² bit units for B-bit operations, including two
   addresses and a transfer, ripple add/subtract/compare, indexed shifts
   or a schoolbook product. XOR/AND sweeps are counted separately. -/

def wordSize (n M w : ℕ) := 32*(n+M+w+1)
def slot (n M w : ℕ) := 32*wordSize n M w^2

/-- Headers and lengths; at most 2M compare/double rounds; compute
    the four seed limits and initialize the source and output ports. -/
def setup (M : ℕ) := 32*(M+1)

/-- Slots per candidate. Up to 64 per matrix cell (two loop tests,
    increments, i+j, two indexed shifts and masks, temporary stores,
    rank packing and list traversal), including terminal rows/columns.
    Up to 32 per source/seed literal for reads, tag/index construction,
    transfer, cursor advancement and record boundaries. The last 64 pay
    for the five-counter rollover and branch even on unselected entries.
    Charging full records on rejection avoids data-dependent budgets. -/
def operations (m l : ℕ) := 64*(m+1)^2 + 32*(l+width m+1) + 64

def debit (F : Bank n M) (w : ℕ) (h : M ≤ 2^m) (x : Input m × Fin M) :=
  (flags h x).2 + operations m F[x.2.val].length * slot n M w

def bill (F : Bank n M) (w : ℕ) (h : M ≤ 2^m) :=
  setup M * slot n M w + ((sweep m M).map (debit F w h)).sum

def clock (F : Bank n M) (w : ℕ) := bill F w (show M ≤ 2^bits M by rw [bits_eq]; exact fit M)

def ticket (n M w m : ℕ) := m*(6*m+3)+14*m+2 + operations m w * slot n M w

lemma ticket_bound (F : Bank n M) (hw : ∀ i : Fin M, F[i.val].length ≤ w)
    (h : M ≤ 2^m) (x : Input m × Fin M) : debit F w h x ≤ ticket n M w m := by
  rw [debit,flags,decision_eq,ticket]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  unfold operations
  have := hw x.2
  omega

lemma bill_bound (F : Bank n M) (hw : ∀ i : Fin M, F[i.val].length ≤ w) (h : M ≤ 2^m) :
    bill F w h ≤ setup M * slot n M w + m*(2^m)^4*M * ticket n M w m := by
  rw [bill,← length]
  apply Nat.add_le_add_left
  generalize sweep m M = xs
  induction xs with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm (_ * _)]
    exact Nat.add_le_add (ticket_bound F hw h x) ih

end PartialComposition.Isolation.Toeplitz
