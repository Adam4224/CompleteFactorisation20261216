module

public import BitYSparseNormalize

@[expose] public section

/-! The initial Euclidean buffers. Reverse the read tape once and
materialize the two constant field words by coefficient tabulation. -/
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

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}
open BitSparsePaidDivision (shift eliminate loop)
open BitSparsePaidScan (take)
open BitSparsePaidQuotient (divide)
open BitSparsePaidFold (inv)
open BitSparsePaidCofactor (cofactor)
open BitSparsePaidUpdate (update Fits)
open BitSparseCorePrice.Recovery (Row)
variable {u v : Row w}
open BitSparsePaidEuclid (run first_mem second_mem)
open BitSparseCorePrice.Recovery (reached natDegree)
open BitSparsePaidRecover (norm recover Good)
open BitSparseCorePrice.Recovery (first second)

open BitSparseCorePrice (pack)
open SparseRecoveryCodec (oneCode)

def oneDigit : T := .branch .arg (lit 1) (lit 0)
theorem one_packed (ew : Within p ρ (num w) i) :
    ∃ r, Within (make p oneDigit) ρ r (i+packCost w) ∧ RPacked w (pack (oneCode w)) r := by
  have each (l : Fin w) : ∃ t, Within oneDigit (push (num l.val) oneDigit ρ) t 4 ∧
      RZ 2 (oneCode w l) t := by
    obtain ⟨k,hk⟩ := l
    cases k with
    | zero => exact ⟨num 1,Within.arg.no .literal,rfl⟩
    | succ k =>
      refine ⟨.nil,Within.arg.positive (Nat.succ_pos k) .literal,?_⟩
      simp only [oneCode,SparseBitField.toBlock,List.getD_cons_succ,List.getD_nil]
      rfl
  obtain ⟨r,er,hr⟩ := make_eval ew (R:=RZ 2) (f:=oneCode w) each
  have : w*4≤w*(44*w.size+67) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨r,er.mono (by unfold packCost; omega),hr⟩

def revBody : T :=
  .branch (.fst .arg) (.snd .arg)
    (.app .self (.mk (.snd (.fst .arg)) (.mk (.fst (.fst .arg)) (.snd .arg))))

theorem rev_body (ha : TapeRep w a x) (hb : TapeRep w b y) (ρ : T) :
    ∃ r, Within revBody (push (.pair x y) revBody ρ) r ((a.length+1)*24) ∧
      TapeRep w (a.reverse++b) r := by
  induction a generalizing b x y with
  | nil =>
    change x=.nil at ha
    subst x
    exact ⟨_,(Within.arg.left.no Within.arg.right).mono (by simp),hb⟩
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    have h : TapeRep w (d::b) (.pair u y) := ⟨_,_,rfl,hu,hb⟩
    obtain ⟨r,er,hr⟩ := ih hx h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨r,(Within.arg.left.yes (Within.self.app
      (Within.arg.left.right.mk (Within.arg.left.left.mk Within.arg.right)) er)).mono
      (by omega),hr⟩

def padBody : T :=
  .branch (.fst .arg) (.mk (.snd (.snd .arg)) (lit 0))
    (.mk (zeroPacked (.fst (.snd .arg)))
      (.app .self (.mk (.app predCode (.fst .arg)) (.snd .arg))))

theorem pad_body (h : RPacked w (pack (oneCode w)) y) (hn : n≤B) (ρ : T) :
    ∃ r,Within padBody (push (.pair (num n) (.pair (num w) y)) padBody ρ)
      r ((n+1)*unitTime w B) ∧
      TapeRep w (BitSparseCorePrice.Recovery.shift n [pack (oneCode w)]) r := by
  induction n with
  | zero =>
    rw [num_zero]
    refine ⟨.pair y .nil,(Within.arg.left.no
      (Within.arg.right.right.mk .literal)).mono ?_,_,_,rfl,h,rfl⟩
    unfold unitTime
    omega
  | succ n ih =>
    obtain ⟨r,er,hr⟩ := ih (by omega)
    let args := T.pair (num (n+1)) (.pair (num w) y)
    let env := push args padBody ρ
    have width : Within (.fst (.snd .arg)) env (num w) 4 := Within.arg.right.left
    obtain ⟨z,ez,hz⟩ := zero_packed width
    have recd := (Within.self (x:=args)).app ((predB Within.arg.left hn).mk Within.arg.right) er
    simp only [BitSparseCorePrice.Recovery.shift,List.replicate_succ,List.cons_append]
    refine ⟨_,(Within.arg.left.positive (Nat.succ_pos n) (ez.mk recd)).mono ?_,_,_,rfl,hz,hr⟩
    rw [Nat.succ_mul (n+1) (unitTime w B)]
    unfold unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.pad_body
