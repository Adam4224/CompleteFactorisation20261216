module

public import BitYPublicSelectRun
public import BitYPublicChildOrder

@[expose] public section

/-! Complete cost of the ordered child list, parametrized by the
charge of testing one member of the report's own label list. -/
noncomputable section
namespace BitYPublic.Select
open BitXCode
open BitXCode (index)
open BitPrivateChildrenInput (needed childList)
open SmallPart (Factors)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
variable {base q : ℕ} {bad : ℤ} {fs zs : Factors} {a b c d e f p x y t ρ : T}

open BitYCost
open BitYSparse (FactorRoom)
open BitYPublic.Children (Small le_test scan_run scanFee)
open BitYLast.Backend (sortFee sort_visits)
open BitYBackend (Cost Rate)
open BitYSparseCode (push)
variable {W L i j k : ℕ} {xs : List ℕ}

theorem lift (r : RL RN xs x) (h : ∀ q∈xs,q.size ≤ W) : RL (Small W) xs x := by
  induction xs generalizing x with
  | nil => exact r
  | cons q xs ih =>
    obtain ⟨_,t,rfl,rfl,rt⟩ := r
    exact ⟨_,_,rfl,⟨rfl,h _ List.mem_cons_self⟩,
      ih rt (fun _ a=>h _ (List.mem_cons_of_mem _ a))⟩

def price (W L : ℕ) := W*fee W L + sortFee W.size (38*W+50) W.size W + scanFee W W + 60

theorem price_rate {X : ℕ → Type} {W L : Cost X} (hw : Rate 0 W) (hl : Rate 0 L) :
    Rate 0 (fun N x => price (W N x) (L N x)) := by
  have c := Rate.c (X:=X)
  have s := ((c 38).left hw).add (c 50)
  have m := (((c 2).left s).add ((c 80).left hw.size)).add (c 600)
  have sort' := ((m.left hw.size).left hw).add (c 30)
  have scan := (hw.left (((c 76).left hw).add (c 200))).add (c 80)
  have pass := hw.left ((hl.add ((c 38).left hw)).add (c 110))
  exact ((pass.add sort').add scan).add (c 60)

theorem body_run (good : FactorRoom W fs) (ask : Asks p bad fs x L)
    (base : ℕ) (ρ : T) (hx : RL RPair fs x) :
    ∃ z, Within (body p) (env p base bad x ρ) z (price W L - 10) ∧
      RL RN (childList base bad fs) z := by
  let e := env p base bad x ρ
  let l := filtered base bad fs fs
  have len : l.length ≤ W := by
    have h := List.length_filter_le (keep base bad fs) (fs.map Prod.fst)
    rw [List.length_map] at h
    exact h.trans good.length
  obtain ⟨v,ev,rv⟩ := filter_run good ask base ρ hx
  have r : RL (Small W) l v := by
    refine lift rv ?_
    intro q h
    obtain ⟨pe,hpe,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact (good.label hpe).1
  let cap := push (.pair leq.right e) sortListCode.right.right (push v sortListCode.right e)
  obtain ⟨t,h,r'⟩ := sort_visits (le_test W e) r cap W.size
    (len.trans (Nat.size_le.mp le_rfl).le) (Nat.size_le_size len)
  have sort : Within (order p) e t (W*fee W L+sortFee W.size (38*W+50) W.size W+30) := by
    have u := Nat.mul_le_mul_left ((2*(38*W+50)+80*W.size+600)*W.size) len
    exact (Within.app (.app .lam ev .lam) .lam (.app .lam
      (Within.outer.left.mk .arg) h)).mono (by unfold sortFee; omega)
  obtain ⟨z,c,rz⟩ := scan_run r' sort
  have u := Nat.mul_le_mul_right (76*W+200) len
  exact ⟨z,c.mono (by unfold price scanFee; rw [List.length_mergeSort]; omega),rz⟩

theorem counted (good : FactorRoom W fs) (ask : Asks p bad fs x L)
    (hx : RL RPair fs x) (ha : Within a ρ (num base) i) (hb : Within b ρ (integer bad) j)
    (hc : Within c ρ x k) :
    ∃ z, Within (.app (.app (.app (code p) a) b) c) ρ z (i+j+k+price W L) ∧
      RL RN (childList base bad fs) z := by
  obtain ⟨z,u,r⟩ := body_run good ask base ρ hx
  exact ⟨_,(Within.app (.app (.app .lam ha .lam) hb .lam) hc u).mono
    (by unfold price; omega),r⟩

end BitYPublic.Select
#print axioms BitYPublic.Select.counted
