module

public import BitXCodeSmallTree

@[expose] public section

/-! A single closure traverses the reached factor tree. Only the chosen
handler receives arguments. Both child values at a split, and the one
base value at a power, are computed by the same closure before invocation.
-/
namespace BitXCode
open SmallPart
set_option autoImplicit false
universe u

def smallSplitCase : T :=
  let left := T.fst (.snd .arg)
  let right := T.snd (.snd .arg)
  let arith := T.app (.app (index 3) (.fst left)) (.fst right)
  let checked := T.app (.app arith (.literal .nil)) (.literal .nil)
  let kids := T.app (.app checked (.snd left)) (.snd right)
  .app (.app kids (.app .self (.snd left))) (.app .self (.snd right))

def smallPowerCase : T :=
  let left := T.fst (.snd .arg)
  let k := T.snd (.snd .arg)
  .app (.app (.app (.app (index 2) (.fst left)) (.snd left)) k) (.app .self (.snd left))

def smallTreeBody : T :=
  let tag := T.fst .arg
  .branch .arg (index 6)
    (.branch tag (.app (.app (index 5) (.snd .arg)) (.literal .nil))
      (.branch (.snd tag) (.app (.app (index 4) (.snd .arg)) (.literal .nil))
        (.branch (.snd (.snd tag)) smallSplitCase smallPowerCase)))

def smallTreeRecCode : T :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam smallTreeBody))))))

theorem tree_rec {M : ∀ n, SmallPart.Tree n → Sort u} (Q : ∀ n t, Rel (M n t)) (ρ : T) :
    Realizes
      (Arrow (Q 1 .one) (fun _ =>
       Arrow (Arrow RN (fun p => Arrow (Erased (SmallPart.Prime p))
         (fun h => Q p (.prime p h)))) (fun _ =>
       Arrow (Arrow RN (fun a => Arrow (Erased (2 ≤ a))
         (fun h => Q a (.exhausted a h)))) (fun _ =>
       Arrow (Arrow RN (fun a => Arrow RN (fun b =>
         Arrow (Erased (2 ≤ a)) (fun ha => Arrow (Erased (2 ≤ b)) (fun hb =>
         Arrow (RT a) (fun l => Arrow (RT b) (fun r =>
         Arrow (Q a l) (fun _ => Arrow (Q b r) (fun _ => Q (a*b) (.split ha hb l r))))))))))
         (fun _ =>
       Arrow (Arrow RN (fun a => Arrow (RT a) (fun t => Arrow RN (fun k =>
         Arrow (Q a t) (fun _ => Q (a^(k+1)) (.power t k)))))) (fun _ =>
       Arrow RN (fun n => Arrow (RT n) (Q n))))))))
      (@Tree.rec M) smallTreeRecCode ρ := by
  apply Realizes.lam
  intro base bv hb
  apply Realizes.lam
  intro prime pv hp
  apply Realizes.lam
  intro exhausted ev he
  apply Realizes.lam
  intro split sv hs
  apply Realizes.lam
  intro power wv hw
  apply Realizes.lam
  intro n nv hn
  clear hn
  apply Realizes.lam
  rintro t _ rfl
  induction t with
  | one => exact ⟨_,.no .arg (lookup_frame 6 bv rfl),hb⟩
  | prime p h =>
    obtain ⟨f,ef,hf⟩ := hp p (num p) rfl
    obtain ⟨x,ex,hx⟩ := hf h .nil rfl
    exact ⟨_,.yes .arg (.no (Eval.left .arg)
      (ex.run (ef.run (lookup_frame 5 pv rfl) (Eval.right .arg)) .literal)),hx⟩
  | exhausted a h =>
    obtain ⟨f,ef,hf⟩ := he a (num a) rfl
    obtain ⟨x,ex,hx⟩ := hf h .nil rfl
    exact ⟨_,.yes .arg (.yes (Eval.left .arg) (.no (Eval.right (Eval.left .arg))
      (ex.run (ef.run (lookup_frame 4 ev rfl) (Eval.right .arg)) .literal))),hx⟩
  | @split a b ha hbb l r il ir =>
    obtain ⟨xl,el,hl⟩ := il
    obtain ⟨xr,er,hr⟩ := ir
    obtain ⟨_,ea,sa⟩ := hs a (num a) rfl
    obtain ⟨_,eb,sb⟩ := sa b (num b) rfl
    obtain ⟨_,ec,sc⟩ := sb ha .nil rfl
    obtain ⟨_,ed,sd⟩ := sc hbb .nil rfl
    obtain ⟨_,ee,se⟩ := sd l (smallTree l) rfl
    obtain ⟨_,ef,sf⟩ := se r (smallTree r) rfl
    obtain ⟨_,eg,sg⟩ := sf _ xl hl
    obtain ⟨_,eh,sh⟩ := sg _ xr hr
    refine ⟨_,.yes .arg (.yes (Eval.left .arg) (.yes (Eval.right (Eval.left .arg))
      (.no (Eval.right (Eval.right (Eval.left .arg))) ?_))),sh⟩
    exact eh.run (eg.run (ef.run (ee.run (ed.run (ec.run (eb.run (ea.run
      (lookup_frame 3 sv rfl) (Eval.left (Eval.left (Eval.right .arg))))
      (Eval.left (Eval.right (Eval.right .arg)))) .literal) .literal)
      (Eval.right (Eval.left (Eval.right .arg)))) (Eval.right (Eval.right (Eval.right .arg))))
      (.app .self (Eval.right (Eval.left (Eval.right .arg))) el))
      (.app .self (Eval.right (Eval.right (Eval.right .arg))) er)
  | @power a t k ih =>
    obtain ⟨v,et,ht⟩ := ih
    obtain ⟨_,ea,sa⟩ := hw a (num a) rfl
    obtain ⟨_,eb,sb⟩ := sa t (smallTree t) rfl
    obtain ⟨_,ec,sc⟩ := sb k (num k) rfl
    obtain ⟨_,ed,sd⟩ := sc _ v ht
    refine ⟨_,.yes .arg (.yes (Eval.left .arg) (.yes (Eval.right (Eval.left .arg))
      (.yes (Eval.right (Eval.right (Eval.left .arg))) ?_))),sd⟩
    exact ed.run (ec.run (eb.run (ea.run (lookup_frame 2 wv rfl)
      (Eval.left (Eval.left (Eval.right .arg)))) (Eval.right (Eval.left (Eval.right .arg))))
      (Eval.right (Eval.right .arg))) (.app .self (Eval.right (Eval.left (Eval.right .arg))) et)

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.tree_rec
