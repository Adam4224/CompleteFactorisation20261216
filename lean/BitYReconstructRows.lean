module

public import BitYReconstructRowsBranch
public import BitYReconstructRowsDebit
public import BitYReconstructEncounterPaid

@[expose] public section

/-! The top archive program retains the encounter stream once and
combines its rational result with the reached field itinerary. -/
namespace BitYReconstruct.Rows
open BitXCode BitYCost BitYReconstruct
open BitYReconstructArchive
open NativeMixedLedger (Archive Family)
open MainInternalChildLoop (Outcome)
open BitPublicBackendClock (rationalRun runRows keyWidths itineraryRun)
open BitPublicRationalReserve (exponentMass)
open LiteralArchiveSquare (itinerary)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 5600000

def entries {raw k : ℕ} (ar : Archive raw k) (ids : List ar.Row) :=
  ids.flatMap (BitYReconstructEncounter.rowEntries ar)

def resultBranch : T :=
  let old := T.fst (.snd (.snd .outer))
  branchBody (.fst old) (.fst (.snd old)) (.fst (.snd (.snd old)))
    (.snd (.snd (.snd (.snd (.snd (.snd old))))))

def afterEncounter : T :=
  let old := T.fst .outer
  let A := T.fst old
  let N := T.fst (.snd old)
  let K := T.fst (.snd (.snd old))
  let R := T.fst (.snd (.snd (.snd old)))
  let F := T.fst (.snd (.snd (.snd (.snd old))))
  let I := T.fst (.snd (.snd (.snd (.snd (.snd old)))))
  .app (.lam resultBranch) (.mk (rationalCode A N K F .arg) (setupCode A R I .arg))

def rowsLoop : T :=
  let R := T.fst (.snd (.snd (.snd .arg)))
  let I := T.fst (.snd (.snd (.snd (.snd (.snd .arg)))))
  .app (.lam afterEncounter) (BitYReconstructEncounter.encounters R I)

def rowsCode (M N K R F I G : T) : T :=
  .app (.lam rowsLoop) (.mk M (.mk N (.mk K (.mk R (.mk F (.mk I G))))))

def work (A n k B C W U : ℕ) :=
  BitYReconstructEncounter.price W+rationalWork (A.size+n.size+k.size+B+C+W+1)+setupWork B+
    itineraryPrice B n U+itinerarySlotsWork k+200*B+500

structure Fits {n raw k : ℕ} (A : ℕ) (ar : Archive raw k) (F : Family n k)
    (ids : List ar.Row) (B W : ℕ) : Prop where
  archiveWidths : width ar≤W
  volume : ∀ r, BitYSparse.volume (ar.record r)≤W
  keyBits : keyWidths (entries ar ids)≤B
  keys : keyWidths (entries ar ids)≤W
  exponents : (exponentMass (entries ar ids)).size≤W
  kBits : k.size≤B
  debitBits : (runRows A ar F ids).2.size≤B

theorem source_eq {raw k n : ℕ} (A : ℕ) (ar : Archive raw k) (F : Family n k) (ids : List ar.Row) :
    runRows A ar F ids=joinResult A ar F ids (rationalRun A F.keyResidue (entries ar ids))
      (setupDebit A ar ids (entries ar ids)) := rfl

theorem bound_segments {raw k n : ℕ} (A B U : ℕ) (ar : Archive raw k) (F : Family n k)
    (ids : List ar.Row) (r : BitPublicOrderClock.Run (Outcome n (ZMod n))) (d : ℕ) :
    r.2+d≤(joinResult A ar F ids r d).2 ∧
    branchCost A B U ar F ids r ≤ itineraryPrice B n U*((joinResult A ar F ids r d).2+1) := by
  rcases r with ⟨r,paid⟩
  cases r with
  | failed => exact ⟨le_rfl,Nat.zero_le _⟩
  | factor v h => exact ⟨le_rfl,Nat.zero_le _⟩
  | row z =>
    let f := (itineraryRun A ar F ids (itinerary k) z).2
    change paid+d≤paid+f+d ∧ itineraryPrice B n U*(f+1) ≤ itineraryPrice B n U*(paid+f+d+1)
    exact ⟨by omega,Nat.mul_le_mul_left _ (by omega)⟩

theorem rows_counted {n k raw A B C W U i j l m q p h : ℕ} {M N K R F I G x y f g ρ : T}
    {ar : Archive raw k} {family : Family n k} {ids : List ar.Row}
    (big : 1<n) (archive : Valid ar x) (idRep : RL (RIndex ar) ids y) (ready : BitYFlag.Ready family f C)
    (limits : Fits A ar family ids B W)
    (fields : Itinerary.Fields A ar family ids (itinerary k) g U B)
    (ha : Within M ρ (num A) i) (hn : Within N ρ (num n) j) (hk : Within K ρ (num k) l)
    (hr : Within R ρ x m) (hf : Within F ρ f q) (hi : Within I ρ y p) (hg : Within G ρ g h) :
    Within (rowsCode M N K R F I G) ρ (runTree (outcomeTree (residue n)) (runRows A ar family ids))
      (i+j+l+m+q+p+h+work A n k B C W U*((runRows A ar family ids).2+1)) := by
  let xs := entries ar ids
  let fee := setupDebit A ar ids xs
  let r := rationalRun A family.keyResidue xs
  let total := (joinResult A ar family ids r fee).2
  have val : runRows A ar family ids=joinResult A ar family ids r fee := source_eq A ar family ids
  have sz : total.size≤B := limits.debitBits
  have seg := bound_segments A B U ar family ids r fee
  have dollars {x : ℕ} (h : x≤r.2+fee) : x.size≤B := (Nat.size_le_size (h.trans seg.1)).trans sz
  let pack := T.pair (num A) (.pair (num n) (.pair (num k) (.pair x (.pair f (.pair y g)))))
  let e := push pack rowsLoop ρ
  have ar0 : Within (.fst (.snd (.snd (.snd .arg)))) e x 6 := Within.arg.right.right.right.left
  have ix0 : Within (.fst (.snd (.snd (.snd (.snd (.snd .arg)))))) e y 8 :=
    Within.arg.right.right.right.right.right.left
  have read := BitYReconstructEncounter.run archive idRep limits.archiveWidths limits.volume ar0 ix0
  rw [Nat.mul_assoc (BitYReconstructEncounter.price W)] at read
  let xTree := listTree entryTree xs
  let e1 := push xTree afterEncounter e
  let s := T.fst .outer
  have a1 : Within (.fst s) e1 (num A) 5 := Within.outer.left.left
  have n1 : Within (.fst (.snd s)) e1 (num n) 6 := Within.outer.left.right.left
  have k1 : Within (.fst (.snd (.snd s))) e1 (num k) 7 := Within.outer.left.right.right.left
  have ar1 : Within (.fst (.snd (.snd (.snd s)))) e1 x 8 := Within.outer.left.right.right.right.left
  have f1 : Within (.fst (.snd (.snd (.snd (.snd s))))) e1 f 9 :=
    Within.outer.left.right.right.right.right.left
  have ix1 : Within (.fst (.snd (.snd (.snd (.snd (.snd s)))))) e1 y 10 :=
    Within.outer.left.right.right.right.right.right.left
  have p1 : Within .arg e1 xTree 2 := Within.arg
  have charge := setup_counted archive idRep limits.kBits limits.keyBits (dollars (x:=fee) (by omega)) a1 ar1 ix1 p1
  have rational := rational_counted big ready limits.keys limits.exponents (dollars (x:=r.2) (by omega))
    a1 n1 k1 f1 p1
  change Within _ _ _ (5+8+10+2+setupWork B*(fee+1)) at charge
  change Within _ _ _ (5+6+7+9+2+rationalWork (A.size+n.size+k.size+B+C+W+1)*(r.2+1)) at rational
  let env := push (branchFrame r fee) resultBranch e1
  let s2 := T.fst (.snd (.snd .outer))
  have a2 : Within (.fst s2) env (num A) 7 := Within.outer.right.right.left.left
  have n2 : Within (.fst (.snd s2)) env (num n) 8 := Within.outer.right.right.left.right.left
  have k2 : Within (.fst (.snd (.snd s2))) env (num k) 9 := Within.outer.right.right.left.right.right.left
  have g2 : Within (.snd (.snd (.snd (.snd (.snd (.snd s2)))))) env g 12 :=
    Within.outer.right.right.left.right.right.right.right.right.right
  have select := branch_counted (Nat.zero_lt_of_lt big) r fee fields sz a2 n2 k2 g2
  have end' := Within.app Within.lam (Within.mk rational charge) select
  have root := Within.app Within.lam read end'
  have args := Within.mk ha (Within.mk hn (Within.mk hk (Within.mk hr (Within.mk hf (Within.mk hi hg)))))
  have complete := Within.app Within.lam args root
  have el := (setup_limits A ar ids xs).2.1
  change (ids.length+1)*(rows ar+1)≤fee at el
  have f₁ : r.2+1≤total+1 := by omega
  have f₂ : fee+1≤total+1 := by omega
  have t₁ : rationalWork (A.size+n.size+k.size+B+C+W+1)*(r.2+1)≤
      rationalWork (A.size+n.size+k.size+B+C+W+1)*(total+1) :=
    Nat.mul_le_mul_left _ f₁
  have t₂ := Nat.mul_le_mul_left (setupWork B) f₂
  have t₃ := Nat.mul_le_mul_left (BitYReconstructEncounter.price W)
    (el.trans (show fee≤total+1 by omega))
  have t₄ := Nat.le_mul_of_pos_right (itinerarySlotsWork k+200*B+500) (show 0<total+1 by omega)
  have t₅ : branchCost A B U ar family ids r ≤ itineraryPrice B n U*(total+1) := seg.2
  rw [val]
  refine complete.mono ?_
  change _ ≤ i+j+l+m+q+p+h+work A n k B C W U*(total+1)
  have ee : work A n k B C W U*(total+1) =
      BitYReconstructEncounter.price W*(total+1)+rationalWork (A.size+n.size+k.size+B+C+W+1)*(total+1)+
      setupWork B*(total+1)+itineraryPrice B n U*(total+1)+(itinerarySlotsWork k+200*B+500)*(total+1) := by
    unfold work
    ring
  rw [ee]
  change _≤BitYReconstructEncounter.price W*(total+1) at t₃
  omega

end
end BitYReconstruct.Rows
