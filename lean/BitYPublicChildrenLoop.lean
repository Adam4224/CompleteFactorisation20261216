module

public import BitYPublicChildrenBind

@[expose] public section

/-! Induct on fuel and only charge the predecessor computation
when a word is returned on the actual suffix. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

open BitAuxiliaryPaidDrive (bind)

theorem worker_run {p : Pay (Outcome N (List Word))} {o : Outcome N Word}
    (ho : OutcomeR N RWord o z)
    (ih : ∀ w, o = .row w → Read N (fetch N f ρ η n) x bits (p bits) K) (q : ℕ) :
    Read N (.pair after (dispatch N f ρ η n q x)) z bits (next p o bits)
      (K + 15*n.size + 1600) := by
  let e := push z after (dispatch N f ρ η n q x)
  cases o with
  | failed =>
    have a := within_eval% after at e using [BitYFlagLaunch.tag (show z.left=.tag 0 from ho.1)]
    exact ⟨_,_,_,_,Call.body a,returning _ _ _,⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,by omega⟩
  | factor d hd =>
    have a := within_eval% after at e using [BitYFlagLaunch.tag (show z.left=.tag 2 from ho.1)]
    exact ⟨_,_,_,_,Call.body a,returning _ _ _,
      ⟨_,rfl,_,_,rfl,⟨rfl,ho.2.1,rfl,trivial⟩,bool_bits bits⟩,by omega⟩
  | row w =>
    exact resumed ho (ih w rfl) q

theorem clock_mono {a b : ℕ} (h : a ≤ b) :
    clock n a L K ≤ clock n b L K := by
  unfold clock extra
  gcongr

theorem clock_step (n w L K : ℕ) :
    K + L + (clock n w L K + 15*n.size + 1600) + 15*(n+1).size + 79*w+1000 ≤
      clock (n+1) w L K := by
  have h : n.size ≤ (n+1).size := Nat.size_le_size (Nat.le_succ n)
  have t : n*extra n w L ≤ n*extra (n+1) w L := by unfold extra; gcongr
  unfold clock
  rw [Nat.succ_mul n (extra (n+1) w L),Nat.succ_mul n K]
  unfold extra at *
  omega

variable {call : ℕ → Pay (Outcome N Word)} {qs : List ℕ}

theorem loop (visits : ∀ q ∈ qs, Visit N f q (call q) (K+L))
    (xs : RL RN qs x) (n : ℕ) (ρ η : T) (bits : List Bool) :
    let out := children call n qs bits
    Read N (fetch N f ρ η n) x bits out (clock n out.1.size L K) := by
  induction n generalizing qs x bits with
  | zero =>
    cases qs with
    | nil =>
      obtain rfl := show x=.nil from xs
      rw [children]
      exact (empty N f ρ η 0 bits).mono (by unfold clock; omega)
    | cons q qs =>
      obtain ⟨_,t,rfl,rfl,_⟩ := xs
      rw [children]
      exact (exhausted N f ρ η q t bits).mono (by unfold clock; omega)
  | succ n ih =>
    cases qs with
    | nil =>
      obtain rfl := show x=.nil from xs
      rw [children]
      exact (empty N f ρ η (n+1) bits).mono (by unfold clock; omega)
    | cons q qs =>
      obtain ⟨_,x,rfl,rfl,hx⟩ := xs
      let r := children call n qs
      let out := bind (call q) (next r) bits
      rw [children]
      change Read N (fetch N f ρ η (n+1)) (.pair (num q) x) bits out (clock (n+1) out.1.size L K)
      refine Read.mono (join (r:=r) (visits q List.mem_cons_self) ?_) (clock_step n out.1.size L K)
      intro o t eq b hb
      refine worker_run hb ?_ q
      rintro w rfl
      have width : (r t).1.size ≤ out.1.size := by
        unfold out BitAuxiliaryPaidDrive.bind
        dsimp only
        rw [eq]
        exact Nat.size_le_size (Nat.le_add_left _ _)
      exact (ih (fun a ha => visits a (List.mem_cons_of_mem q ha)) hx t).mono (clock_mono width)

end BitYPublic.Children
#print axioms BitYPublic.Children.loop
