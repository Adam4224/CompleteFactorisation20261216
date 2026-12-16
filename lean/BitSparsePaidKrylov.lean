module

public import BitSparsePaidVector

@[expose] public section

/-! Astra 6.2. The clock follows the observation and replay loops with their
actual scalar arguments. Its price is linear in the number of passes. -/
namespace BitSparsePaidKrylov
open BitSparsePaidFold
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def dotList {m w : ℕ} (f : Word) (hf : f.length≤w+1) (a b : Vector m w) (xs : List (Fin m)) :
    Paid (BitSparseCorePrice.sum (xs.map (fun i=>BitSparseCorePrice.product f (a.get i) (b.get i))))
      (xs.length*(50*(w+1)^2+8*(w+1)+6)+(w+1)) :=
  match xs with
  | [] => by
    simpa only [List.length_nil,zero_mul,zero_add,List.map_nil,BitSparseCorePrice.sum] using
      charge (BitSparseCorePrice.pack (w:=w) 0) (w+1)
  | i::tail => by
    let p := mul f hf (a.get i) (b.get i)
    let r := dotList f hf a b tail
    let q := plus p.value r.value
    refine ⟨q.value,p.work+r.work+q.work+6,?_,?_⟩
    · exact q.agrees.trans (by rw [p.agrees,r.agrees]; rfl)
    · have h := p.fits
      have h' := r.fits
      have h'' := q.fits
      simp only [List.length_cons,Nat.succ_eq_add_one]
      nlinarith only [h,h',h'']

abbrev dotBudget (m w : ℕ) := m*(50*(w+1)^2+8*(w+1)+6)+(w+1)

def dot {m w : ℕ} (f : Word) (hf : f.length≤w+1) (a b : Vector m w) :
    Paid (BitSparseCorePrice.dot f a b) (dotBudget m w) := by
  apply widen (dotList f hf a b (List.finRange m))
  simp [dotBudget]

abbrev combineBudget (m w : ℕ) := m*(50*(w+1)^2+(8*(w+1)+3))+4*m

def combine {m w : ℕ} (f : Word) (hf : f.length≤w+1) (a : Packed w) (x z : Vector m w) :
    Paid (BitSparseCorePrice.combine f a x z) (combineBudget m w) := by
  let p := tab fun i=>next (mul f hf a (x.get i)) fun b=>
    BitSparsePaidVector.overhead (plus b (z.get i)) 3
  apply widen p
  simp [combineBudget]

abbrev step (m c S w : ℕ) :=
  S*(8*(w+1)+3)+(m+c)*(w+1+4+50*(w+1)^2+2+4)+dotBudget m w+combineBudget m w+8

abbrev edges {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m))) :=
  (SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length

theorem observe_bound (a z b n : ℕ) :
    a + (z + (n*(a+z+b+8)+1+4)) ≤ (n+1)*(a+z+b+8)+1 := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem replay_bound (a z b n base : ℕ) :
    a + (n*(a+z+b+8)+base+(b+4)) ≤ (n+1)*(a+z+b+8)+base := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

def observe {m c w : ℕ} (f : Word) (hf : f.length≤w+1)
    (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (u : Vector m w)
    (n : ℕ) (x : Vector m w) :
    Paid (BitSparseCorePrice.observe f fw bw d e u n x).1 (n*step m c (edges fw bw) w+1) :=
  match n with
  | 0 => by simpa only [zero_mul,zero_add,BitSparseCorePrice.observe] using charge ([] : List (Packed w)) 1
  | n+1 => by
    let p := next (BitSparsePaidVector.advance f hf fw bw d e x) fun y =>
      next (dot f hf u x) fun z =>
        next (observe f hf fw bw d e u n y) fun tail => charge (z::tail) 4
    exact widen p (observe_bound _ _ (combineBudget m w) n)

def replay {m c w : ℕ} (f : Word) (hf : f.length≤w+1)
    (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (p : List (Packed w)) (x : Vector m w) :
    Paid (BitSparseCorePrice.replay f fw bw d e p x).1
      (p.length*step m c (edges fw bw) w+(m*(w+1)+4*m)) :=
  match p with
  | [] => by
    apply widen (tab (fun _ : Fin m=>charge (BitSparseCorePrice.pack (w:=w) 0) (w+1)))
    simp
  | k::tail => by
    let p := next (BitSparsePaidVector.advance f hf fw bw d e x) fun y =>
      next (replay f hf fw bw d e tail y) fun z =>
        BitSparsePaidVector.overhead (combine f hf k x z) 4
    exact widen p (replay_bound _ (dotBudget m w) _ tail.length _)

end BitSparsePaidKrylov
set_option linter.hashCommand false in
#print axioms BitSparsePaidKrylov.observe
set_option linter.hashCommand false in
#print axioms BitSparsePaidKrylov.replay
