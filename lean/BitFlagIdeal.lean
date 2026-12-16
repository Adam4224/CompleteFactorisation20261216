module

public import BitFlagAtom
public import BitFlagLists

@[expose] public section

/-! Astra 6.2. Follow the actual factor-list exclusion before computing a
slope. The retained entries carry their original parity and word exponent. -/
namespace BitFlagIdeal
open MainInternalRequestLoop (Atom Word)
open BitSparsePaidFold BitFlagLists
open BitFlagAtom (wordBill inverseBill)
open BitPublicLiftClock (divideTicks)
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Label := SelectedFieldColumns.Label×ZMod 2

def entryWidth (a : Atom) (pe : ℕ×ℕ) := max (max pe.1.size pe.2.size) (max a.point.1.size a.point.2.size)

def atomBill (A : ℕ) (bad : ℤ) (a : Atom) (pe : ℕ×ℕ) :=
  let w := entryWidth a pe
  divideTicks A bad (pe.1:ℤ)+inverseBill A w+2*wordBill A w+7

def atom (A : ℕ) (bad : ℤ) (a : Atom) (xs : SmallPart.Factors) :
    Paid (LiteralPublicFlags.atomEntries bad a xs) (sumPrice (atomBill A bad a) xs+1) :=
  match xs with
  | [] => by simpa [sumPrice,LiteralPublicFlags.atomEntries] using charge ([] : List Label) 1
  | (p,e)::tl => by
    let r := atom A bad a tl
    let w := entryWidth a (p,e)
    let test := divideTicks A bad (p:ℤ)
    have hr := r.fits
    by_cases skip : (p:ℤ)∣bad
    · refine ⟨r.value,test+r.work+4,?_,?_⟩
      · simpa only [LiteralPublicFlags.atomEntries,if_pos skip] using r.agrees
      · simp only [sumPrice,List.map_cons,List.sum_cons,atomBill] at hr ⊢
        dsimp only [test]; omega
    · have hw : p.size≤w ∧ a.point.1.size≤w ∧ a.point.2.size≤w := by
        dsimp only [w,entryWidth]; omega
      let z := BitFlagAtom.slope A p a.point.1 a.point.2 w hw.1 hw.2.1 hw.2.2
      refine ⟨(⟨p,z.value⟩,(e:ZMod 2))::r.value,test+z.work+wordBill A w+r.work+7,?_,?_⟩
      · rw [z.agrees,r.agrees,LiteralPublicFlags.atomEntries,if_neg skip]
      · have hz := z.fits
        simp only [sumPrice,List.map_cons,List.sum_cons,atomBill] at hr ⊢
        dsimp only [test,w] at *; omega

def word (A : ℕ) (bad : ℤ) (xs : Word) :=
  flatten (fun a : Atom=>atom A bad a a.algebraic) xs

def weighted (A : ℕ) (bad : ℤ) (w : (ℕ×ℕ)×Word) :=
  let p := word A bad w.2
  let f := fun x : Label=>(x.1,(w.1.2:ZMod 2)*x.2)
  let g := gather (fun x : Label=>charge (f x) (wordBill A w.1.2.size)) p.value
  (g.value,p.work+g.work)

theorem weighted_value (A : ℕ) (bad : ℤ) (w : (ℕ×ℕ)×Word) :
    (weighted A bad w).1=(LiteralPublicFlags.idealEntries bad w.2).map (fun x=>(x.1,(w.1.2:ZMod 2)*x.2)) := by
  let f := fun x : Label=>(x.1,(w.1.2:ZMod 2)*x.2)
  let p := word A bad w.2
  exact (gather (fun x : Label=>charge (f x) (wordBill A w.1.2.size)) p.value).agrees.trans
    (congrArg (List.map f) p.agrees)

end BitFlagIdeal
set_option linter.hashCommand false in
#print axioms BitFlagIdeal.weighted_value
