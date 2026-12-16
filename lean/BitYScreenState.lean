module

public import BitYScreenShape
public import BitYPrivateExtractAdapter

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}

open MainPrivateScreenReports (baseCutoff cutoff Merged advance)
open SmallPart (value)

abbrev StateR (a : ℕ) : Rel (State a) := fun s =>
  more (RFactors s.factors) (more (RN s.remaining)
    (more (Erased _ s.valid) (more (Erased _ s.product) (more (Erased _ s.remaining_pos) (fun _ => True)))))

abbrev ReportR (N : ℕ) (i : Fin 5) (a : ℕ) : Rel (Report N i a) := fun r =>
  more (RT a r.base) (more (RT (extract (baseCutoff N i) r.base).2 r.fast) (fun _ => True))

def proofData := T.pair .nil (.pair .nil (.pair .nil .nil))
def stateTree (s : State a) := T.pair (factorsTree s.factors) (.pair (num s.remaining) proofData)

theorem state_repr (s : State a) : StateR a s (stateTree s) :=
  ⟨factors_repr _,rfl,rfl,rfl,rfl,trivial⟩

theorem factors_eq {fs : Factors} (h : RFactors fs t) : t=factorsTree fs := by
  induction fs generalizing t with
  | nil => exact h
  | cons z zs ih =>
    obtain ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,r⟩ := h
    rw [ih r]
    rfl

theorem value_le {fs : Factors} (ok : ∀ pe∈fs, Nat.Prime pe.1 ∧ 0<pe.2) :
    2^fs.length ≤ value fs := by
  induction fs with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨prime,expo⟩ := ok p (List.mem_cons_self ..)
    have rem := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    have step : 2≤p.1^p.2 := prime.two_le.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right prime.pos expo)
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul step rem

theorem limits (s : State a) : 0<a ∧ s.factors.length≤a.size ∧ s.remaining≤a := by
  have l := value_le s.valid
  have pos : 0 < value s.factors := lt_of_lt_of_le (by positivity : 0<2^s.factors.length) l
  have h := Nat.size_le_size (l.trans ((Nat.le_mul_of_pos_right _ s.remaining_pos).trans_eq s.product))
  rw [Nat.size_pow] at h
  exact ⟨(Nat.mul_pos pos s.remaining_pos).trans_eq s.product,by omega,(Nat.le_mul_of_pos_left _ pos).trans_eq s.product⟩

theorem update_shape (pos : 0<N) (s : State a) (r : Report N i s.remaining) :
    stateTree (BitLiteralWindowScan.update pos i s r) =
      T.pair (factorsTree (s.factors++((extract (baseCutoff N i) r.base).1++(extract (cutoff N i) r.fast).1)))
        (.pair (num (extract (cutoff N i) r.fast).2) proofData) := by
  rw [BitLiteralWindowScan.update_eq,stateTree,MainPrivateScreenReports.advance_exact,List.append_assoc]
  change T.pair _ (.pair (num (extract (cutoff N i) (Merged r)).2) proofData) = _
  rw [Merged,FastEllipticMergedReport.extraction (base:=baseCutoff N i) (y:=cutoff N i) (min_le_right _ _) r.base r.fast]

end BitYScreen
#print axioms BitYScreen.update_shape
