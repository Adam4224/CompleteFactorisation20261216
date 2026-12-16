module

public import BitYSparseShape

@[expose] public section

/-! Branch equations for the mounted trial. The length limit for the
replay is derived from recovery on these specific observations. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}
open BitSparsePaidKrylov (observe replay dot combine step)
variable {u : Vector m w} {B : ℕ}
open BitSparsePaidScan (zero trim)
open BitSparseCorePrice.Recovery (shape Tape)
open BitSparsePaidRecover (recover Good)
open BitSparsePaidTrial (trial budget)
open BitSparsePaidCheck (check)
variable {i : Fin m} {a : Tape w}

theorem obs_len (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (u v : Vector m w) :
    (observe f hf fw bw d e u (2*m) v).value.length=2*m := by
  rw [(observe f hf fw bw d e u (2*m) v).agrees]
  have h := congrArg (fun q : List (SparseRecoveryCodec.Code w)×ℕ=>q.1.length)
    (BitSparseCorePrice.observe_decode f fw bw d e u (2*m) v)
  simp only [List.length_map] at h
  exact h.trans (BitSparseIndexed.observe_visits _ _ _ _ _ _ _ _).1

def lastTrial (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m) (d : Vector m w) (e : Vector c w) (v : Vector m w)
    (a : Tape w) (n : ℕ) : Reply×ℕ :=
  let t := trim a.tail
  let z := replay f hf fw bw d e t.value v
  let r := check bw i z.value
  (r.value,n+t.work+z.work+r.work+20*(w+1))

def afterTrial (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m) (d : Vector m w) (e : Vector c w) (v : Vector m w)
    (r : Option (Tape w)) (n : ℕ) : Reply×ℕ :=
  match r with
  | none => (none,n+3)
  | some a => if shape a then lastTrial hf fw bw i d e v a n else (none,n+20*(w+1))

def observed (valid : Good w f) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (v u : Vector m w) :=
  observe f (good_length valid) fw bw d e u (2*m) v

def recovered (valid : Good w f) (wp : 0<w) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m) (d : Vector m w) (e : Vector c w) (v u : Vector m w) :=
  recover f valid wp m (Nat.zero_lt_of_lt i.isLt) (observed valid fw bw d e v u).value
    (obs_len (good_length valid) fw bw d e u v)

theorem trial_model (valid : Good w f) (wp : 0<w) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (i : Fin m) (d : Vector m w) (e : Vector c w) (v u : Vector m w) :
    let answer := trial f valid wp fw bw i d e v u
    let r := recovered valid wp fw bw i d e v u
    (answer.value,answer.work)=afterTrial (good_length valid) fw bw i d e v r.value
      ((observed valid fw bw d e v u).work+r.work) := by
  dsimp only [trial]
  split
  · rename_i eq
    change (recovered valid wp fw bw i d e v u).value=none at eq
    conv => rhs; rw [eq]
    rfl
  · rename_i a eq
    change (recovered valid wp fw bw i d e v u).value=some a at eq
    conv => rhs; rw [eq]
    split
    · rename_i h
      conv => rhs; rw [afterTrial,ite_eq_left h]
      rfl
    · rename_i h
      conv => rhs; rw [afterTrial,ite_eq_right h]
      rfl

theorem recovered_len (valid : Good w f) (wp : 0<w)
    (hit : (recovered valid wp fw bw i d e v u).value=some a) : a.length≤2*m+1 := by
  have eq := (recovered valid wp fw bw i d e v u).agrees.symm.trans hit
  obtain ⟨s,rfl⟩ := valid
  exact BitSparsePaidTrial.return_length s wp m (Nat.zero_lt_of_lt i.isLt) _ a
    (obs_len (good_length ⟨s,rfl⟩) fw bw d e u v) eq

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.trial_model
