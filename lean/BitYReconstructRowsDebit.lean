module

public import BitYReconstructArchivePaid
public import BitYReconstructRationalWidths

@[expose] public section

/-! The archive and encounter terms of the setup debit are generated
by binary products. Each original argument is evaluated once. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYFeasible BitYReconstructArchive
open NativeMixedLedger (Archive)
open LiteralPublicRational (Entry)
open BitPublicBackendClock (keyWidths)
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
variable {raw k A B i j l u : ℕ} {ar : Archive raw k} {ids : List ar.Row}
variable {entries : List Entry} {M R I E x t ρ : T}

def setupDebit (A : ℕ) (ar : Archive raw k) (ids : List ar.Row) (entries : List Entry) :=
  64*(A+1)*(ids.length+1)*(rows ar+1)+64*(A+1)*(entries.length+1)*(keyWidths entries+1)^2

def setupWork (B : ℕ) := 9*debitFactorWork B+8000*B+10000

theorem setupWork_mono : Monotone setupWork := by
  intro a b h
  unfold setupWork debitFactorWork
  gcongr

theorem setupWork_small : Small id setupWork := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  have z : Small id debitFactorWork := (w.mul (((Small.const 64).mul w).add (.const 60))).add (.const 22)
  exact (((Small.const 9).mul z).add ((Small.const 8000).mul w)).add (.const 10000)

theorem setup_limits (A : ℕ) (ar : Archive raw k) (ids : List ar.Row) (entries : List Entry) :
    let d := setupDebit A ar ids entries
    A+1≤d ∧ (ids.length+1)*(rows ar+1)≤d ∧ ids.length+1≤d ∧ rows ar+1≤d ∧
      entries.length+1≤d ∧ keyWidths entries+1≤d := by
  intro d
  have base : 0<64*(A+1) := by positivity
  have x : 64*(A+1)*((ids.length+1)*(rows ar+1)) ≤ d := by
    rw [←Nat.mul_assoc]
    exact Nat.le_add_right _ _
  have y : 64*(A+1)*(entries.length+1)*(keyWidths entries+1)^2 ≤ d := Nat.le_add_left _ _
  have lx := (Nat.le_mul_of_pos_left _ base).trans x
  have ly := (Nat.le_mul_of_pos_right (64*(A+1)*(entries.length+1))
    (pow_pos (Nat.succ_pos _) 2)).trans y
  have sq : keyWidths entries+1 ≤ (keyWidths entries+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨(Nat.le_mul_of_pos_left _ (by decide : 0<64)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ly),
    lx,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans lx,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans lx,(Nat.le_mul_of_pos_left _ base).trans ly,
    sq.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans y)⟩

def setupBody :=
  let A := T.arg.fst
  let R := T.arg.snd.fst
  let I := T.arg.snd.snd.fst
  let E := T.arg.snd.snd.snd
  let w := suc (Rational.widths E)
  plus (productDebit [natural 64,suc A,suc (lengthCode I),suc (rowsCode R)])
    (productDebit [natural 64,suc A,suc (lengthCode E),w,w])

def setupCode (M R I E : T) := setupBody.lam.app (M.mk (R.mk (I.mk E)))

theorem setup_counted (ha : Valid ar x) (hi : RL (RIndex ar) ids t) (count : k.size ≤ B)
    (keys : keyWidths entries ≤ B) (fit : (setupDebit A ar ids entries).size ≤ B)
    (hm : Within M ρ (num A) i) (hx : Within R ρ x j) (ht : Within I ρ t l)
    (he : Within E ρ (listTree entryTree entries) u) :
    Within (setupCode M R I E) ρ (num (setupDebit A ar ids entries))
      (i+j+l+u+setupWork B*(setupDebit A ar ids entries+1)) := by
  let d := setupDebit A ar ids entries
  obtain ⟨pa,_,pi,pr,pe,pw⟩ := setup_limits A ar ids entries
  have bound {a : ℕ} (h : a≤d) : a.size ≤ B := (Nat.size_le_size h).trans fit
  have idw := bound ((Nat.le_succ _).trans pi)
  have rw' := bound ((Nat.le_succ _).trans pr)
  have ew := bound ((Nat.le_succ _).trans pe)
  let ctx := (num A).pair (x.pair (t.pair (listTree entryTree entries)))
  have arg := Within.arg (x:=ctx) (f:=.pair setupBody ρ)
  have sw := suc_small arg.left (bound ((Nat.le_succ _).trans pa))
  have rows' := suc_small (rows_run ha arg.right.left) rw'
  have ilen := suc_small (length_run hi arg.right.right.left) idw
  have elen := suc_small (length_run (entry_repr entries) arg.right.right.right) ew
  have w := suc_small (Rational.widths_counted arg.right.right.right keys)
    (bound ((Nat.le_succ _).trans pw))
  have left := DebitFactors.cons (by decide : 0<64) (Within.literal (y:=num 64))
    (.cons (Nat.succ_pos A) sw (.cons (Nat.succ_pos ids.length) ilen
      (.cons (Nat.succ_pos (rows ar)) rows' .nil)))
  have right := DebitFactors.cons (by decide : 0<64) (Within.literal (y:=num 64))
    (.cons (Nat.succ_pos A) sw (.cons (Nat.succ_pos entries.length) elen
      (.cons (Nat.succ_pos (keyWidths entries)) w (.cons (Nat.succ_pos (keyWidths entries)) w .nil))))
  have eq : 64*((A+1)*((ids.length+1)*((rows ar+1)*1)))+
      64*((A+1)*((entries.length+1)*((keyWidths entries+1)*((keyWidths entries+1)*1))))=d := by
    unfold d setupDebit
    ring
  have cap := bound (le_of_eq eq)
  have cl := (Nat.size_le_size (Nat.le_add_right _ _)).trans cap
  have cr := (Nat.size_le_size (Nat.le_add_left _ _)).trans cap
  have out := plus_small (left.run cl) (right.run cr) cl cr
  rw [eq] at out
  have paid := Within.app Within.lam (Within.mk hm (Within.mk hx (Within.mk ht he))) out
  let H := 2000*B+2000
  have r : rowFee ar ≤ H*d :=
    Nat.mul_le_mul (by unfold unitCost width H; omega) pr
  have a : unitCost ids.length.size*(ids.length+1) ≤ H*d :=
    Nat.mul_le_mul (by unfold unitCost H; omega) pi
  have b : unitCost entries.length.size*(entries.length+1) ≤ H*d :=
    Nat.mul_le_mul (by unfold unitCost H; omega) pe
  have c : 2*((120*B+100)*entries.length) ≤ H*d := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold H; omega) ((Nat.le_succ _).trans pe)
  have all : 4*(H*d) ≤ setupWork B*d := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold setupWork H; omega)
  have more : 9*debitFactorWork B+220*B+500 ≤ setupWork B := by unfold setupWork; omega
  refine paid.mono ?_
  change _ ≤ i+j+l+u+setupWork B*(d+1)
  simp only [List.length_cons,List.length_nil]
  rw [Nat.mul_succ (setupWork B)]
  omega

end BitYReconstruct
#print axioms BitYReconstruct.setup_counted
