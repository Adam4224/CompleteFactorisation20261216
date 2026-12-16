module

public import BitYSetupRun
public import BitYVisits

@[expose] public section

/-! The installed field finalizer re-materializes the accepted field in
its stored record. Pay this second table construction explicitly. -/
namespace BitYSetup.Field
open BitXCode BitYCost BitYProbeCount
open BitXCode (index)
open FieldIncidences (Form)
open MainInternalChildLoop (Outcome)
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
noncomputable section

def storeFee (n : ℕ) := price n (access (n+3)+20)+85
def headValue (Q r : ℕ) := Guard.pass (.pair (num Q) (num r))

theorem write_cost {N n Q r : ℕ} (out : Outcome N (Form (n+2))) {ρ w : T}
    (hn : get ρ 4 = num n) (hh : get ρ 1 = headValue Q r) (hw : get ρ 0 = w) :
    ∃ y, Within write (.pair (Guard.out out) (.pair write ρ)) y (storeFee n) := by
  cases out with
  | failed =>
    exact ⟨_,(Within.no Within.arg.left Within.arg).mono (by unfold storeFee; omega)⟩
  | factor d hd =>
    exact ⟨_,(Within.yes Within.arg.left (Within.yes Within.arg.left.right Within.arg)).mono
      (by unfold storeFee; omega)⟩
  | row F =>
    let z := T.pair (Guard.pass (fn F)) (.pair write ρ)
    have a := exact_cost (BitYTrie.frame_counted 5 (num n) (ρ:=z) (by
      change get ρ 4 = num n; exact hn))
    have b := exact_cost (BitYTrie.frame_counted 2 (headValue Q r) (ρ:=z) (by
      change get ρ 1 = headValue Q r; exact hh))
    have c := exact_cost (BitYTrie.frame_counted 1 w (ρ:=z) hw)
    have x : Within .arg z (Guard.pass (fn F)) 2 := Within.arg
    have load := counted a x.right.left (read F)
    have pair := b.right.left
    have saved := pair.left.mk (pair.right.mk (c.mk (load.mk (Within.literal (y:=.nil)))))
    have store : Within save z _ _ :=
      (Within.literal (y:=.tag 1)).mk (saved.mk (Within.literal (y:=.nil)))
    exact ⟨_,(Within.yes x.left (Within.no x.left.right store)).mono (by unfold storeFee; omega)⟩

def applyBase := T.app (.app (index 2) (.fst (val (index 1)))) (.snd (val (index 1)))
def finalFee (N n Q r len A K B : ℕ) :=
  A+(N.size+n+Q.size+r.size+len+K+B+2)^Guard.exponent+storeFee n+170

theorem body_cost {N n Q r A K B : ℕ} [NeZero N] {base : ℕ → ℕ → Form (n+2)}
    {xs : List (Option ℤ)} {u v ρ : T}
    (hN : get ρ 5 = num N) (hn : get ρ 4 = num n) (hb : get ρ 2 = u)
    (hh : get ρ 1 = headValue Q r) (hx : get ρ 0 = Guard.tree xs)
    (ib : InitR n base u) (ix : RL (RO RI) xs (Guard.tree xs))
    (app : Within applyBase ρ v A)
    (cost : ∀ j, Call v (num j.val) (integer (base Q r j)) K)
    (size : ∀ j, (base Q r j).natAbs.size ≤ B) (tape : ∀ i, (Guard.read xs i).natAbs.size ≤ B) :
    ∃ y, Within (finishBody Guard.program) ρ y (finalFee N n Q r xs.length A K B) ∧
      OutcomeR N (Strong n) (BitNumericalFieldSetup.finish (N:=N) base (.row (Q,r)) xs) y := by
  have a := exact_cost (BitYTrie.frame_counted 5 _ hN)
  have b := exact_cost (BitYTrie.frame_counted 4 _ hn)
  have c := exact_cost (BitYTrie.frame_counted 1 _ hh)
  have d : Within .arg ρ (Guard.tree xs) 2 := by
    have e := exact_cost (BitYTrie.frame_counted 0 _ hx)
    exact e
  have pair := c.right.left
  have run := Guard.counted (N:=N) (n:=n) (Q:=Q) (r:=r) (f:=base Q r)
    a b Within.literal pair.left pair.right app d cost size tape
  obtain ⟨y,save⟩ := write_cost (BitNumericalFieldSetup.run (N:=N) Q r (base Q r) xs) hn hh hx
  have full : Within (finishBody Guard.program) ρ y (finalFee N n Q r xs.length A K B) :=
    (Within.yes c.left (Within.no c.left.right (Within.app .lam run save))).mono
      (by unfold finalFee; omega)
  have row : OutcomeR N (RP RN RN) (.row (Q,r)) (headValue Q r) :=
    ⟨rfl,⟨_,_,rfl,rfl,rfl⟩,trivial⟩
  obtain ⟨x,ev,good⟩ := entry Guard.realizes hN hn hb hh hx ib row ix
  have eq := (BitYVisits.unique (BitYVisits.reached full.value) (BitYVisits.reached ev)).1
  exact ⟨y,full,eq.symm ▸ good⟩

end
end BitYSetup.Field
#print axioms BitYSetup.Field.body_cost
