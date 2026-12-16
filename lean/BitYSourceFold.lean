module

public import BitYFlagPower

@[expose] public section

/-! Linear traversals of the row verifier's modular products and unit flags. -/
namespace BitYSource
open BitXCode BitYCost
open BitYPublic (RPair RAtom RWord RRecords)
open BitYFeasible (Fast Small Num)
open BitYFlag (Link Sequence Block Recs Atoms Factors)
open BitYPre (Coeff Modulus)
open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
noncomputable section

variable {S U α : Type} {e : S→T} {w n : S→ℕ} {R : Rel α} {xs : S→List α}

def foldBody : T :=
  .branch (.snd .arg) (.snd (.fst .arg))
    (.app (.app (.app zmodMulCode (.fst (.fst .arg))) (.fst (.snd .arg)))
      (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))

def factorFee (n : ℕ) := 700*(n.size+1)^2+64

theorem fold_run {m : ℕ} (hm : 0<m) (xs : List (ZMod m)) (ρ : T) :
    Within foldBody (push (.pair (.pair (num m) (residue m 1)) (packList (xs.map (residue m)))) foldBody ρ)
      (residue m xs.prod) (xs.length*factorFee m+12) := by
  induction xs with
  | nil =>
    exact (Within.no Within.arg.right Within.arg.left.right).mono (by simp)
  | cons a xs ih =>
    let t := T.pair (num m) (residue m 1)
    let x := T.pair t (.pair (residue m a) (packList (xs.map (residue m))))
    have u : Within .arg (push x foldBody ρ) x 2 := .arg
    rw [List.prod_cons]
    exact (u.right.yes (BitYPre.mod_mul_counted (a:=a) hm u.left.left u.right.left
      (Within.app .self (u.left.mk u.right.right) ih))).mono (by
        rw [List.length_cons,Nat.succ_mul]
        unfold factorFee BitYPre.residueBasicCost
        omega)

theorem modular (ctx : Modulus e w n) {ys : ∀ s,List (ZMod (n s))}
    (h : Block e w (fun s=>(ys s).map (residue (n s)))) :
    Coeff e w n (fun s=>(ys s).prod) := by
  obtain ⟨p,_,hp,run⟩ := (ctx.num.fast.pair (Coeff.one ctx).fast).pair h.fast
  have len : Small w (fun s=>(ys s).length) := h.len.mono (by simp)
  have fee : Small w (fun s=>factorFee (n s)) :=
    ((Small.const 700).mul ((ctx.num.width.add (.const 1)).pow 2)).add (.const 64)
  exact ⟨.app (.lam foldBody) p,_,
    (((Small.const 1).add hp).add ((len.mul fee).add (.const 12))).add (.const 1),
    fun s c=>.app .lam (run s c) (fold_run (ctx.pos s) _ _)⟩

theorem prod (ctx : Modulus e w n) (h : Sequence R e w xs) (f : ∀ s,α→ZMod (n s))
    (each : Coeff (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>n r.src) (fun r=>f r.src r.a)) :
    Coeff e w n (fun s=>((xs s).map (f s)).prod) := by
  apply modular ctx
  simp only [List.map_map]
  exact Block.map h _ each.fast

def allBody : T :=
  .branch .arg (.literal (.bit true))
    (.branch (.fst .arg) (.literal .nil) (.app .self (.snd .arg)))

theorem all_run (f : α→Bool) (xs : List α) (ρ : T) :
    Within allBody (push (packList (xs.map (fun x=>.bit (f x)))) allBody ρ)
      (.bit (xs.all f)) (xs.length*18+5) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons a xs ih =>
    let t := packList (xs.map (fun x=>.bit (f x)))
    have u : Within .arg (push (.pair (.bit (f a)) t) allBody ρ) (.pair (.bit (f a)) t) 2 := .arg
    rw [List.all_cons,List.length_cons,Nat.succ_mul]
    apply Within.mono (u.yes ?_) (by show 2+(xs.length*18+19)+1 ≤ _; omega)
    cases b : f a
    · simp only [b] at u ⊢
      exact (u.left.no .literal).mono (by omega)
    · simp only [b,Bool.true_and] at u ⊢
      exact (u.left.yes (Within.app .self u.right ih)).mono (by omega)

theorem every (h : Sequence R e w xs) (f : S→α→Bool)
    (each : Fast (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>.bit (f r.src r.a))) :
    Fast e w (fun s=>.bit ((xs s).all (f s))) := by
  obtain ⟨p,_,hp,run⟩ := h.map (fun s x=>.bit (f s x)) each
  exact ⟨.app (.lam allBody) p,_,
    (((Small.const 1).add hp).add ((h.len.mul (.const 18)).add (.const 5))).add (.const 1),
    fun s c=>.app .lam (run s c) (all_run _ _ _)⟩

end
end BitYSource
#print axioms BitYSource.prod
#print axioms BitYSource.every
